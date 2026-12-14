module

public import GraphicMI.AdaptiveSplit
public import GraphicMI.SolverPair

/-!
# Simultaneous verification with a shared on-demand table

Both child trees are combined before evaluation. The lookup key omits
the side, so equal requests from the two graphs reuse the same bits,
exactly as in the original pair verifier.
-/

@[expose] public section

namespace GraphicMI

open Adaptive MeasureTheory WordRAM Restart
open scoped ENNReal

namespace Adaptive.Tree

variable {ι : Type*} {T : ι → Type*} {β : Type*} [DecidableEq ι]
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (P : Source T)

/-- Every online computation extends to a full table, even on null sets. -/
theorem consistent (t : Tree T β) (c : Cache T) (ω : Bits) :
    ∃ τ, t.eval (complete c τ) = t.online P c ω := by
  induction t generalizing c ω with
  | ret x => exact ⟨fun _ => Classical.choice inferInstance,rfl⟩
  | ask i next ih =>
    rw [online]
    cases hi : lookup c i with
    | some x =>
      obtain ⟨τ,hτ⟩ := ih x c ω
      refine ⟨τ,?_⟩
      rw [eval,show complete c τ i = x by simp [complete,hi]]
      exact hτ
    | none =>
      let x := (P i).value ω
      obtain ⟨τ,hτ⟩ := ih x (⟨i,x⟩ :: c) ((P i).rest ω)
      refine ⟨Function.update τ i x,?_⟩
      rw [eval,show complete c (Function.update τ i x) i = x by simp [complete,hi],
        ← complete_push hi]
      exact hτ

theorem online_table (t : Tree T β) (ω : Bits) : ∃ τ, t.eval τ = t.online P [] ω :=
  t.consistent P [] ω

end Adaptive.Tree

namespace LGraph.LocalSplit

set_option synthInstance.maxSize 2048

variable {V W E : Type*} [Fintype E] [DecidableEq E] {G : LGraph V E} {H : LGraph W E}
  {k l N b A : ℕ} {L : G.LayerOracle N (b+1) A} {R : H.LayerOracle N (b+1) A}
  (F : LocalSplit L) (D : LocalSplit R)

abbrev PairCells (E : Type*) (N b A : ℕ) :=
  Cell (E := E) (N := N) (d := Nat.clog 2 N) (b+1) A

abbrev FirstTape (E : Type*) (k l N b A : ℕ) :=
  ScaledInput E (scaledAlphabet k l N) N (b+1) A

noncomputable def bothTrees (k l : ℕ) (I : Finset E) :
    Tree (PairCells E N b A) (Option (G.DoublePacking H k l)) :=
  (F.descend _ (Nat.clog 2 N) id I k).bind fun left =>
  (D.descend _ (Nat.clog 2 N) id I l).bind fun right =>
    .ret (DoublePacking.combine I left right)

theorem bothTrees_eval (k l : ℕ) (I : Finset E) (τ : Table (PairCells E N b A)) :
    (F.bothTrees D k l I).eval τ =
      DoublePacking.combine I (L.descend (Nat.clog 2 N) I k (layers τ))
        (R.descend (Nat.clog 2 N) I l (layers τ)) := by
  simp only [bothTrees,Tree.eval_bind,Tree.eval,descend_eval,id]

theorem bothTrees_size (k l : ℕ) (I : Finset E) (τ : Table (PairCells E N b A)) :
    (F.bothTrees D k l I).weight cellSize τ ≤
      2 * Nat.clog 2 N * I.card + (k-1 + (l-1)) := by
  have hl := F.descend_size τ (Nat.clog 2 N) id I k
  have hr := D.descend_size τ (Nat.clog 2 N) id I l
  simp only [bothTrees,Tree.weight_bind,Tree.weight_ret,Nat.mul_assoc]
  omega

variable (plan : ∀ w, ScaledPlan (ScaledModel.pair G H k l) (ScaledState G H)
    w (scaledStep N) (scaledAlphabet k l N))
  (a : E → ℤ)
  (S : PrefixSampler (FirstTape E k l N b A)) (P : Source (PairCells E N b A))
  [NeZero k] [NeZero l]

noncomputable def verifyOnline (ω : Bits) : Option (G.DoublePacking H k l) :=
  (F.bothTrees D k l (ScaledPlan.run plan a (b+1) A (S.value ω))).online P [] (S.rest ω)

/-- Every online answer is possible under the paper's full-table experiment. -/
theorem verifyOnline_table (ω : Bits) :
    ∃ τ, G.verifyPair H plan L R a τ = F.verifyOnline D plan a S P ω := by
  obtain ⟨τ,hτ⟩ := (F.bothTrees D k l (ScaledPlan.run plan a (b+1) A (S.value ω))).online_table
    P (S.rest ω)
  rw [bothTrees_eval] at hτ
  exact ⟨(S.value ω,layers τ),hτ⟩

theorem verifyOnline_law (B : Option (G.DoublePacking H k l) → Prop) :
    coins {ω | B (F.verifyOnline D plan a S P ω)} =
      uniform (PairInput E k l N b A) {τ | B (G.verifyPair H plan L R a τ)} := by
  let trees := fun t => F.bothTrees D k l (ScaledPlan.run plan a (b+1) A t)
  refine (first_law P S trees B).trans ?_
  simp only [trees,bothTrees_eval]
  exact uniform_equiv (Equiv.prodCongr (Equiv.refl _) layers)
    (fun τ => B (G.verifyPair H plan L R a τ))

/-- Includes the ordered transcript of all split requests, with duplicates. -/
theorem pair_transcript_law (B : Option (G.DoublePacking H k l) × Cache (PairCells E N b A) → Prop) :
    let trees := fun t => F.bothTrees D k l (ScaledPlan.run plan a (b+1) A t)
    coins {ω | B ((trees (S.value ω)).logged.online P [] (S.rest ω))} =
      uniform (PairInput E k l N b A) {τ | B ((trees τ.1).logged.eval (layers.symm τ.2))} := by
  let trees := fun t => (F.bothTrees D k l (ScaledPlan.run plan a (b+1) A t)).logged
  refine (first_law P S trees B).trans ?_
  exact uniform_equiv (Equiv.prodCongr (Equiv.refl _) layers)
    (fun τ => B ((trees τ.1).eval (layers.symm τ.2)))

theorem verifyOnline_exact (hN : Fintype.card E ≤ N) {ω : Bits}
    {B : G.DoublePacking H k l} (h : F.verifyOnline D plan a S P ω = some B) : B.Optimal a := by
  obtain ⟨τ,hτ⟩ := F.verifyOnline_table D plan a S P ω
  exact G.verifyPair_exact H plan L R a hN τ (hτ.trans h)

theorem verifyOnline_reject (hN : Fintype.card E ≤ N) (hkl : k+l ≤ N) (hb : 0 < b)
    (hA : 1 ≤ A) (ha : ∀ i, a i ≤ (A : ℤ)) :
    coins {ω | F.verifyOnline D plan a S P ω = none} ≤ ((N^b : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := G.verifyPair_guarantee H (NeZero.pos k) (NeZero.pos l) plan L R a hN hkl hb hA ha
  exact (F.verifyOnline_law D plan a S P (· = none)).le.trans (PrefixSampler.restart_reject h)

theorem verifyOnline_realized :
    let trees := fun t => F.bothTrees D k l (ScaledPlan.run plan a (b+1) A t)
    ∀ᵐ ω ∂coins, ∃ q r, S.read ω = some (q,S.value ω) ∧
      (trees (S.value ω)).read P [] (skipBits q ω) =
        some (r,F.verifyOnline D plan a S P ω) :=
  first_realized P S (fun t => F.bothTrees D k l (ScaledPlan.run plan a (b+1) A t))

end LGraph.LocalSplit

end GraphicMI
