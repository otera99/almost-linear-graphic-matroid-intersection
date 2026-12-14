module

public import GraphicMI.Ram.ChildGather
public import GraphicMI.Ram.ResultSlices
public import GraphicMI.Ram.Restrict

/-!
# Extract a recursive request from the last circulation

`flag` distinguishes a pair (0) from a split (1), and `side` selects
the left (0) or right (1) child. The two extra gate counts are read
from the information cells left by the last round. The entire solver
result is preserved, even when both sides read the very same mask.
-/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep WordRAM.Std

wram_def extract (pack : ℕ) (m,o,h,flag,side,info,dst,src,target,labels,out) {
  g := mem[info]
  q := mem[info+1]
  off := flag*m
  right := off+((o+g)+((m+m)+(g+g)))
  act := right+((h+q)+((m+m)+(q+q)))+flag
  mask := dst+(act+side*off)
  c := pack(m,labels,mask,out)
  j := pack(m,src,mask,out+c)
  k := pack(m,target,mask,out+c+c)
  return c
}

variable {m n r o g h q flag side w f pack N : ℕ} {p : Program} {xs : List ℕ}
  (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m)) (id : Fin m → ℕ)

def beginMask (m o g h q flag side : ℕ) :=
  flag*m+sideLen m o g+sideLen m h q+flag+side*(flag*m)

def Mask (xs : List ℕ) (S : Finset (Fin m)) (j : ℕ) :=
  j ≤ xs.length ∧ ∀ dst : ℕ, ∃ F : Assn,
    Assn.list dst xs = Assn.list (dst+j) (Restrict.bitmap S) * F

theorem mask_of_slice {flow : List ℕ} {i j : ℕ}
    (H : Project.Slice xs flow (bitmap (Equiv.refl _) S) i j) :
    Mask xs S j := by
  refine ⟨H.2.1,fun dst => ?_⟩
  obtain ⟨F,hF⟩ := H.2.2 dst
  refine ⟨Assn.list (dst+i) flow * F,?_⟩
  rw [hF,mul_assoc,mul_left_comm]
  rfl

theorem supplied {H : LGraph (Fin r) (Fin m)} {T U : Finset (Fin m)}
    {L : CentroidRoots.Side G T N} {R : CentroidRoots.Side H U N}
    {A B : Finset (Fin m)} {left : L.scene.Arc → ℕ} {right : R.scene.Arc → ℕ}
    (hs : Project.supplied L R xs left right A B flag) :
    Mask xs A (beginMask m L.o L.g R.o R.g flag 0) ∧
    Mask xs B (beginMask m L.o L.g R.o R.g flag 1) := by
  simp only [beginMask,zero_mul,one_mul,Nat.add_zero]
  exact ⟨mask_of_slice A hs.1,mask_of_slice B hs.2⟩

def request (out : ℕ) :=
  Assn.list out (filtered S id) *
  Assn.list (out+S.card) (srcCells (G.restrict (Restrict.index S))) *
  Assn.list (out+S.card+S.card) (dstCells (G.restrict (Restrict.index S)))

def extractSpec (xs : List ℕ) (o g h q flag side w : ℕ) : Spec Unit where
  pre _ args := ⨆ (info : ℕ) (dst : ℕ) (src : ℕ) (target : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,flag,side,info,dst,src,target,labels,out] ∧
      dst+xs.length < 2^w ∧ out+3*m < 2^w⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list src (srcCells G) * Assn.list target (dstCells G) *
    Assn.list labels (data id) * Assn.free out (3*m)
  post _ args c := ⨆ (info : ℕ) (dst : ℕ) (src : ℕ) (target : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,flag,side,info,dst,src,target,labels,out] ∧ c = S.card⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list src (srcCells G) * Assn.list target (dstCells G) *
    Assn.list labels (data id) * request G S id out

def retain (F : Assn) := F

theorem request_eq (out : ℕ) :
    request G S id out =
      Assn.list out (filtered S id) *
      Assn.list (out+S.card) (filtered S (fun i => (G.src i).val)) *
      Assn.list (out+S.card+S.card) (filtered S (fun i => (G.dst i).val)) := rfl

set_option maxHeartbeats 2000000 in
theorem extract_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some (extract pack))
    (hk : p.procs[pack]? = some gather)
    (hm : Mask xs S (beginMask m o g h q flag side)) :
    Meets w p f ((extractSpec G S id xs o g h q flag side w).withCost fun _ _ =>
      180*m+260) := by
  have hc : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have hj := hm.1
  unfold beginMask sideLen at hj
  have ha := gather_meets S id hw hk
  sep_enter u with hd ho
  obtain ⟨F,hF⟩ := hm.2 dst
  unfold beginMask sideLen at hF
  rw [← show retain F = F by rfl] at hF
  iterate 6 sep_step
  subst_vars
  sep_apply hF
  sep_step from (3*m)
  clear ha
  have ha := gather_meets S (fun i => (G.src i).val) hw hk
  sep_apply show Assn.list src (srcCells G) = Assn.list src (data fun i => (G.src i).val) from rfl
  sep_step from (3*m-S.card)
  clear ha
  have ha := gather_meets S (fun i => (G.dst i).val) hw hk
  sep_apply show Assn.list target (dstCells G) = Assn.list target (data fun i => (G.dst i).val) from rfl
  sep_step from (3*m-S.card-S.card)
  subst_vars
  sep_apply hF.symm
  sep_apply (request_eq G S id out).symm
  sep_run

end GraphicMI.Ram.Child
