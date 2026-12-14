module

public import GraphicMI.Ram.ChildBoot
public import GraphicMI.Ram.ChildExtract
public import GraphicMI.Ram.Arena

/-!
# From a final circulation directly to a compact child graph

The first three columns are the labels in the original numbering and
the new endpoints. A header at offset 3m contains the child's label
count and rank, then the forest mask and the representative table.
-/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep WordRAM.Std CentroidRoots

wram_def start (readP bootP : ℕ) (m,o,h,flag,side,info,dst,src,target,labels,out) {
  c := readP(m,o,h,flag,side,info,dst,src,target,labels,out)
  mem[out+3*m] := c
  n := bootP(c,out+c,out+3*m+1)
  return n
}

def block (u : ℕ) :=
  [start (u+1) (u+3),extract (u+2),gather] ++ bootBlock (u+3)

def space (m : ℕ) := 18*m+2

variable {m n o g h q flag side w u : ℕ} {p : Program} {xs : List ℕ}
  (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m)) (id : Fin m → ℕ)

def keys := Compact.values G (Restrict.index S) Fin.val
def vertices := (Compact.names (keys G S)).card
noncomputable def graph := Compact.graph G (Restrict.index S) Fin.val

noncomputable def ready (out : ℕ) :=
  Assn.list out (filtered S id) * (out+3*m ↦ S.card) *
    initialized (graph G S) (out+S.card) (out+3*m+1)

noncomputable def startSpec (xs : List ℕ) (o g h q flag side w : ℕ) : Spec Unit where
  pre _ args := ⨆ (info : ℕ) (dst : ℕ) (src : ℕ) (target : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,flag,side,info,dst,src,target,labels,out] ∧
      dst+xs.length < 2^w ∧ out+space m < 2^w⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list src (srcCells G) * Assn.list target (dstCells G) *
    Assn.list labels (data id) * Assn.free out (space m)
  post _ args v := ⨆ (info : ℕ) (dst : ℕ) (src : ℕ) (target : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,flag,side,info,dst,src,target,labels,out] ∧ v = vertices G S⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list src (srcCells G) * Assn.list target (dstCells G) *
    Assn.list labels (data id) * ready G S id out

theorem request_keys (out : ℕ) :
    request G S id out =
      Assn.list out (filtered S id) * Assn.list (out+S.card) (List.ofFn (keys G S)) := by
  rw [keys,Compact.input_arrays,Assn.list_append,List.length_ofFn,←mul_assoc]
  rfl

theorem split_space (out : ℕ) :
    Assn.free out (space m) = Assn.free out (3*m) * (out+3*m ↦ 0) *
      Assn.free (out+3*m+1) (Boot.scratch S.card+1) *
      Assn.free (out+3*m+1+(Boot.scratch S.card+1)) (15*(m-S.card)) := by
  have hs : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  rw [show space m = 3*m + ((Boot.scratch S.card+1 + 15*(m-S.card))+1) by
    unfold space Boot.scratch; omega, Assn.free_add',Assn.free_succ,Assn.free_add' (out+3*m+1)]
  simp only [mul_assoc]

def time (m c : ℕ) := 180*m + Boot.bound c + 360

theorem boot_at (hp : p.HasAt u (block u)) : p.HasAt (u+3) (bootBlock (u+3)) := by
  unfold block at hp
  exact tail_at hp

set_option maxHeartbeats 1900000 in
theorem start_meets (hw : 7 < 2^w) (hp : p.HasAt u (block u))
    (hm : Mask xs S (beginMask m o g h q flag side)) :
    Meets w p u ((startSpec G S id xs o g h q flag side w).withCost fun _ _ =>
      time m S.card) := by
  have h0 : p.procs[u]? = some (start (u+1) (u+3)) := hp 0 (by simp [block])
  have h1 : p.procs[u+1]? = some (extract (u+2)) := hp 1 (by simp [block])
  have h2 : p.procs[u+2]? = some gather := hp 2 (by simp [block])
  have hr := extract_meets G S id (by omega : 1 < 2^w) h1 h2 hm
  have hb := boot_meets (keys G S) (graph G S) (boot_at hp) hw rfl
    (Compact.compacted_graph G (Restrict.index S) Fin.val)
  have hc : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have hn : vertices G S ≤ 2*S.card := (Compact.card_le (keys G S)).trans_eq (two_mul _).symm
  sep_enter ghost with hd ho
  unfold space at ho
  sep_apply split_space S out
  sep_step from ()
  subst c
  sep_step
  sep_apply request_keys G S id out
  have hz : out+3*m+1+1+Boot.scratch S.card < 2^w := by unfold Boot.scratch; omega
  sep_step from ()
  sep_apply (ready.eq_def G S id out).symm
  sep_run
  unfold time
  have ht := Boot.cost_le hn
  unfold vertices keys at ht
  omega
  exact hn_1

end GraphicMI.Ram.Child
