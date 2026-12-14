module

public import GraphicMI.Ram.PackLaunch

/-! Frame the original endpoints, the answer table and the environment
through the root split. In the recursive verifier the original scores
are framed instead. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep CentroidRoots TrialSetup Normalize ScaledTrial Fresh.Driver

set_option maxHeartbeats 2000000
variable {n m N b A k w : ℕ} (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (x : Addr)

abbrev Size := (live G G).card
abbrev Labels := Restrict.index (live G G)
noncomputable abbrev Graph := Child.graph G (live G G)
abbrev Src (N : ℕ) := Source (Graph G) N

def originalEnv (N b A k : ℕ) := Node.environment (x.hdr m k) x.sg x.sz N b A (-a)

def reserve (N b A k : ℕ) :=
  Assn.list x.s (srcCells G) * Assn.list x.t (dstCells G) * (x.base ↦ 0) *
    Assn.free (x.base+1) (2*k) * x.work m N b A k

noncomputable def active (X : Src G N) (b A k w : ℕ) :=
  originalEnv a x N b A k * Fresh.Driver.input X (Fin.val ∘ Labels G) m (x.root m k) *
  tail w (x.out m k)

theorem sources (hm : m ≤ N) :
    Child.ready G (live G G) Fin.val (x.root m k) ≤
    ⨆ X : Src G N, Fresh.Driver.input X (Fin.val ∘ Labels G) m (x.root m k) := by
  let S := live G G
  let r := x.root m k+3*m+1+1+S.card
  have h : Child.rootsAt (Child.graph G S) r ≤
      ⨆ X : Src G N, Assn.list r (column (Child.vertices G S) X.roots) := by
    rw [Child.rootsAt,Assn.iSup_le_iff']
    intro v
    rw [Assn.pure_mul_le]
    intro hv
    exact Assn.le_iSup_of ⟨v,hv,left_loopless G G,Child.compact G S,by
      simpa using (live_le G G).trans hm⟩ le_rfl
  unfold Child.ready Child.initialized
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl h)) ?_
  rw [Assn.mul_iSup,Assn.mul_iSup,Assn.iSup_le_iff']
  intro X
  refine Assn.le_iSup_of X ?_
  simp only [Fresh.Driver.input,bits_initial,mask_out]
  exact le_rfl

theorem isolate (hm : m ≤ N) :
    initialized G a x N b A k w ≤
    ⨆ X : Src G N, active G a x X b A k w * reserve G x N b A k := by
  unfold initialized
  refine le_trans (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl (sources G x hm)) le_rfl) ?_
  rw [Assn.mul_iSup,Assn.iSup_mul,Assn.iSup_le_iff']
  intro X
  refine Assn.le_iSup_of X (le_of_eq ?_)
  unfold input active originalEnv Node.environment reserve
  ac_rfl

theorem flat_active (X : Src G N) : Flat (active G a x X b A k w) := by
  dsimp only [active,originalEnv,Node.environment,Fresh.Driver.input,tail]
  repeat' first | apply Flat.list | apply Flat.mul | apply Flat.cell

theorem flat_init : Flat (initialized G a x N b A k w) := by
  dsimp only [initialized,input,Addr.work,Child.ready,Child.initialized,Child.rootsAt,tail]
  repeat' first | exact Node.flat_workspace | apply Flat.list | apply Flat.mul | apply Flat.cell |
    apply Flat.pure | (apply Flat.sup; intro)

variable (I B : Finset (Fin (Size G)))

noncomputable def children (k : ℕ) := Child.both (Graph G) (Graph G) I B (Fin.val ∘ Labels G) (x.out m k)

noncomputable def verifying (N b A k w base : ℕ) :=
  x.work m N b A k * children G x I B k * tail w base * (x.base ↦ 0) * Assn.free (x.base+1) (2*k)

theorem reframe (base : ℕ) :
    originalEnv a x N b A k * children G x I B k * tail w base * reserve G x N b A k =
    verifying G x I B N b A k w base *
      (input G a x * Assn.list (x.hdr m k) [N,b,A,x.sg,x.sz]) := by
  unfold originalEnv reserve Node.environment verifying input
  ac_rfl

theorem flat_verify (base : ℕ) : Flat (verifying G x I B N b A k w base) := by
  dsimp only [verifying,children,Addr.work,Child.both,Child.ready,Child.initialized,Child.rootsAt,tail]
  repeat' first | exact Node.flat_workspace | apply Flat.list | apply Flat.mul | apply Flat.cell |
    apply Flat.pure | (apply Flat.sup; intro)

theorem flat_after (Z : Option (G.Packed k)) (last : ℕ) : Flat (after G a x w k Z last) := by
  unfold after input
  have hz : Flat (Machine.packReceipt Fin.val (x.base+1) Z) := by
    cases Z with
    | none => exact fun h => h
    | some B => exact receipt_flat Fin.val (x.base+1) (some B.blocks)
  repeat' first | exact hz | apply Flat.mul | apply Flat.list | apply Flat.cell

theorem close {hf : Heap} {st : State} (Z : Option (G.Packed k)) (last : ℕ)
    (ho : Owned w hf
      (result w (x.work m N b A k) x.base (Child.status Z) (Machine.packReceipt Fin.val (x.base+1) Z) last *
        (input G a x * Assn.list (x.hdr m k) [N,b,A,x.sg,x.sz])) st) :
    Owned w hf (after G a x w k Z last) st := by
  refine Owned.discard (R := x.work m N b A k * Assn.list (x.hdr m k) [N,b,A,x.sg,x.sz])
    (ho.mono (le_of_eq ?_)) (flat_after G a x Z last)
  unfold after result
  ac_rfl

theorem next_free {last : ℕ} {hf : Heap} {st : State} {Z : Option (G.Packed k)}
    (h : Owned w hf (after G a x w k Z last) st) (hw : x.base < 2^w) : x.base < last := by
  by_contra! hle
  have hi : x.base-last < (List.replicate (2^w-last) (0:ℕ)).length := by simp; omega
  unfold after tail Assn.free at h
  rw [Assn.list_eq_mid hi,Nat.add_sub_of_le hle] at h
  obtain ⟨_,⟨_,_,_,_,hd,_,_,⟨_,_,_,_,_,rfl,_,⟨_,_,_,_,_,rfl,_,_,⟨rfl,_⟩⟩,_⟩,
    ⟨_,_,_,_,_,rfl,_,⟨rfl,_⟩,_⟩⟩,_⟩ := h
  have hd' := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd).1).2
  have hd'' := (Heap.disjoint_union_right.mp hd').1
  simp [Heap.disjoint_single_left] at hd''

end GraphicMI.Ram.PackTrial
