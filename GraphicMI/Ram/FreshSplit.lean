module

public import GraphicMI.Ram.FreshFork

/-!
# A split and two context-dependent recursive calls

The request is fixed before taking the current sample. Both children
receive their own representative columns, then the left subtree and
the right subtree consume consecutive, disjoint parts of the stream.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM LGraph

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

variable {V E κ β : Type*} {G : LGraph V E} {N k n b A : ℕ}
  (p : Program) (c : ℕ) (F : Choose κ G N b A)

abbrev Sub (κ : Type*) (G : LGraph V E) (N b A : ℕ) :=
  κ → (D : Local G N) → (k : ℕ) →
    Tree (Tape (N := N) b A) (Option (G.Blocks k D.edges))

variable [DecidableEq E] (next : Sub κ G N b A) (ctx : κ) (D : Local G N)
  (hk : 2 ≤ k) (hu : k ≤ N) (a : E → ℤ)
  (join : (Z : G.SplitAnswer D.edges k a) → Option (G.Blocks (k/2) Z.left) →
    Option (G.Blocks (k-k/2) Z.right) → Option β)

noncomputable def split : Tree (Tape (N := N) b A) (Option β) :=
  .ask (D.ticket hk hu) fun τ =>
    let Z := D.answer p c hk hu a τ
    let I := D.result p c hk hu a τ
    let L := F ctx D (D.ticket hk hu) τ false I.toLeft
    let R := F ctx D (D.ticket hk hu) τ true I.toRight
    fork (next L.1 (D.child I.toLeft L.2) (k/2))
      (next R.1 (D.child I.toRight R.2) (k-k/2)) (join Z)

theorem split_bound (h : ∀ ctx D k, Bound size (next ctx D k) (n*D.m+(k-1))) :
    Bound size (split p c F next ctx D hk hu a join) ((n+1)*D.m+(k-1)) := by
  have he : (n+1)*D.m+(k-1) = size (D.ticket hk hu)+(n*D.m+(k-2)) := by
    rw [Local.weight,Nat.succ_mul]
    omega
  rw [he]
  refine Bound.ask fun τ => ?_
  let Z := D.answer p c hk hu a τ
  have hcard : Z.left.card+Z.right.card ≤ D.m := by
    rw [← Finset.card_union_of_disjoint Z.disjoint,← D.edges_card]
    exact Finset.card_le_card Z.inside
  let I := D.result p c hk hu a τ
  have hi : I.toLeft.card+I.toRight.card ≤ D.m := by
    change (I.toLeft.map D.ix).card+(I.toRight.map D.ix).card ≤ D.m at hcard
    simpa only [Finset.card_map] using hcard
  apply Bound.mono (Bound.fork (h _ _ _) (h _ _ _))
  have := Nat.mul_le_mul_left n hi
  rw [Nat.mul_add] at this
  change n*I.toLeft.card+(k/2-1)+(n*I.toRight.card+(k-k/2-1)) ≤ _
  omega

theorem split_all {B : Option β → Prop}
    (h : ∀ Z L R, B (join Z L R)) : All B (split p c F next ctx D hk hu a join) := by
  intro τ
  apply All.fork
  exact h (D.answer p c hk hu a τ)

variable (P : Adaptive.Source (Tape (N := N) b A))

theorem split_bad (hn : 0 < N) (ha : ∀ e, a e ≤ (A : ℤ)) (hd : k ≤ 2^(n+1))
    (h : ∀ ctx D k, 1 ≤ k → k ≤ N → k ≤ 2^n → G.Packing k D.edges →
      Bad P (N^b) (k-1) (next ctx D k) (· = none))
    (ok : ∀ Z L R, L ≠ none → R ≠ none → join Z L R ≠ none) :
    Bad P (N^b) (k-1) (split p c F next ctx D hk hu a join) (· = none) := by
  rw [pow_succ] at hd
  refine Bad.rewrite (r := 1+(k/2-1+(k-k/2-1)))
    (Fresh.ask (D.failure p c hk hu a hn ha b) ?_) (by omega)
  intro τ good
  have hz := not_not.mp good
  refine Bad.fork (h _ _ (k/2) (by omega) (by omega) (by omega) hz.1)
    (h _ _ (k-k/2) (by omega) (by omega) (by omega) hz.2) ?_
  exact ok (D.answer p c hk hu a τ)

end GraphicMI.Ram.Fresh
