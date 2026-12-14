module

public import GraphicMI.Ram.ChildPresentation

/-! # Preparing two compact children in one call -/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep

wram_def children (startP : ℕ) (m,o,h,flag,info,dst,s1,t1,s2,t2,labels,out) {
  a := out+2
  b := a+(18*m+2)
  l := startP(m,o,h,flag,0,info,dst,s1,t1,labels,a)
  mem[out] := l
  r := startP(m,o,h,flag,1,info,dst,s2,t2,labels,b)
  mem[out+1] := r
  return b+(18*m+2)
}

def code (u : ℕ) := [children (u+3),leaf,node] ++ block (u+3)

def bothSpace (m : ℕ) := 2+space m+space m
def bothTime (m x y : ℕ) := time m x + time m y + 180

variable {m n r o g h q w u f : ℕ} {p : Program} {xs : List ℕ}
  (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
  (A B : Finset (Fin m)) (id : Fin m → ℕ)

theorem split_both (out m : ℕ) :
    Assn.free out (bothSpace m) =
      (out ↦ 0) * (out+1 ↦ 0) * Assn.free (out+2) (space m) *
      Assn.free (out+2+space m) (space m) := by
  rw [bothSpace,Assn.free_add',Assn.free_add' out 2]
  have h : Assn.free out 2 = (out ↦ 0) * (out+1 ↦ 0) := by
    rw [Assn.free_succ]
    exact congrArg _ (Assn.list_singleton (out+1) 0)
  rw [h,Nat.add_assoc out 2]

noncomputable def both (out : ℕ) :=
  (out ↦ vertices G A) * (out+1 ↦ vertices H B) *
    ready G A id (out+2) * ready H B id (out+2+space m)

noncomputable def pairSpec (xs : List ℕ) (o g h q w : ℕ) : Spec Unit where
  pre _ args := ⨆ (info : ℕ) (dst : ℕ) (s1 : ℕ) (t1 : ℕ) (s2 : ℕ) (t2 : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,0,info,dst,s1,t1,s2,t2,labels,out] ∧
      dst+xs.length < 2^w ∧ out+bothSpace m < 2^w⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list s1 (srcCells G) * Assn.list t1 (dstCells G) *
    Assn.list s2 (srcCells H) * Assn.list t2 (dstCells H) *
    Assn.list labels (data id) * Assn.free out (bothSpace m)
  post _ args y := ⨆ (info : ℕ) (dst : ℕ) (s1 : ℕ) (t1 : ℕ) (s2 : ℕ) (t2 : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,0,info,dst,s1,t1,s2,t2,labels,out] ∧ y = out+bothSpace m⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list s1 (srcCells G) * Assn.list t1 (dstCells G) *
    Assn.list s2 (srcCells H) * Assn.list t2 (dstCells H) *
    Assn.list labels (data id) * both G H A A id out

noncomputable def splitSpec (xs : List ℕ) (o g h q w : ℕ) : Spec Unit where
  pre _ args := ⨆ (info : ℕ) (dst : ℕ) (s1 : ℕ) (t1 : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,1,info,dst,s1,t1,s1,t1,labels,out] ∧
      dst+xs.length < 2^w ∧ out+bothSpace m < 2^w⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list s1 (srcCells G) * Assn.list t1 (dstCells G) *
    Assn.list labels (data id) * Assn.free out (bothSpace m)
  post _ args y := ⨆ (info : ℕ) (dst : ℕ) (s1 : ℕ) (t1 : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,o,h,1,info,dst,s1,t1,s1,t1,labels,out] ∧ y = out+bothSpace m⌝ *
    (info ↦ g) * (info+1 ↦ q) * Assn.list dst xs *
    Assn.list s1 (srcCells G) * Assn.list t1 (dstCells G) *
    Assn.list labels (data id) * both G G A B id out

theorem block_at (hp : p.HasAt u (code u)) : p.HasAt (u+3) (block (u+3)) := by
  unfold code at hp
  exact tail_at hp

variable (hp : p.HasAt u (code u)) (hw : 18 < 2^w)
include hp hw

set_option maxHeartbeats 2200000 in
theorem pair_meets (hL : Mask xs A (beginMask m o g h q 0 0))
    (hR : Mask xs A (beginMask m o g h q 0 1)) :
    Meets w p u ((pairSpec G H A id xs o g h q w).withCost fun _ _ =>
      bothTime m A.card A.card) := by
  have h0 : p.procs[u]? = some (children (u+3)) := hp 0 (by simp [code])
  have hl := start_meets G A id (by omega : 7 < 2^w) (block_at hp) hL
  have hr : True → Meets w p (u+3) ((startSpec H A id xs o g h q 0 1 w).withCost
      fun _ _ => time m A.card) := fun _ => start_meets H A id (by omega : 7 < 2^w) (block_at hp) hR
  have he : 18*m+2 = space m := rfl
  sep_enter ghost with hd ho
  unfold bothSpace at ho
  sep_apply split_both out m
  iterate 2 sep_step
  subst_vars
  sep_step from ()
  sep_step
  clear hl
  have hl := hr trivial
  sep_step from ()
  sep_step
  sep_apply (both.eq_def G H A A id out).symm
  sep_run
  all_goals first | (unfold bothTime; omega) | (unfold bothSpace space; omega)

set_option maxHeartbeats 2200000 in
theorem split_meets (hL : Mask xs A (beginMask m o g h q 1 0))
    (hR : Mask xs B (beginMask m o g h q 1 1)) :
    Meets w p u ((splitSpec G A B id xs o g h q w).withCost fun _ _ =>
      bothTime m A.card B.card) := by
  have h0 : p.procs[u]? = some (children (u+3)) := hp 0 (by simp [code])
  have hl := start_meets G A id (by omega : 7 < 2^w) (block_at hp) hL
  have hr : True → Meets w p (u+3) ((startSpec G B id xs o g h q 1 1 w).withCost
      fun _ _ => time m B.card) := fun _ => start_meets G B id (by omega : 7 < 2^w) (block_at hp) hR
  have he : 18*m+2 = space m := rfl
  sep_enter ghost with hd ho
  unfold bothSpace at ho
  sep_apply split_both out m
  iterate 2 sep_step
  subst_vars
  sep_step from ()
  sep_step
  clear hl
  have hl := hr trivial
  sep_step from ()
  sep_step
  sep_apply (both.eq_def G G A B id out).symm
  sep_run
  all_goals first | (unfold bothTime; omega) | (unfold bothSpace space; omega)

end GraphicMI.Ram.Child
