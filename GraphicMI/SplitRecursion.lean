module

public import GraphicMI.SplitOracle

/-! Recursive recovery of a partition using at most k-1 splits. The union
bound is over internal nodes. Increasing the split exponent by one suffices
to recover the desired overall exponent when k ≤ N. -/

@[expose] public section
namespace GraphicMI.LGraph.SplitOracle

variable {V E Ω : Type*} [DecidableEq E] [Fintype Ω] {G : LGraph V E}
  {S : Finset E} {K M k A n : ℕ} (Q : G.SplitOracle Ω K M A)

theorem descend_risk (hA : 1 ≤ A) (hk : 1 ≤ k) (hK : k ≤ K)
    (hn : k ≤ 2 ^ n) (hp : G.Packing k S) :
    Risk M (k-1) (fun τ => Q.descend n S k τ = none) := by
  induction n generalizing k S with
  | zero =>
    have he : k = 1 := by rw [pow_zero] at hn; omega
    exact Risk.never fun _ => atLeaf_ok he hp
  | succ n ih =>
    by_cases h : 2 ≤ k ∧ k ≤ K
    · have he : k - 1 = 1 + (k / 2 - 1 + (k - k / 2 - 1)) := by omega
      rw [he]
      apply Risk.fresh (Q.failures S k h.1 h.2 (fun _ => 1) (by intro; exact_mod_cast hA))
      intro x hx
      let Z := Q.call S k h.1 h.2 (fun _ => 1) x
      have hz : Z.Legal := not_not.mp hx
      rw [pow_succ] at hn
      have hl := ih (by omega : 1 ≤ k / 2) (by omega) (by omega) hz.1
      have hr := ih (by omega : 1 ≤ k - k / 2) (by omega) (by omega) hz.2
      refine (hl.add hr).mono ?_
      intro τ ht
      simp only [descend, dite_eq_left h, Fin.tail_cons] at ht
      exact (assemble_none Z (Z.full hp) _ _).mp ht
    · have he : k = 1 := by omega
      apply Risk.never
      intro τ
      rw [descend,dite_eq_right h]
      exact atLeaf_ok he hp

variable [Fintype E] (hk : 2 ≤ k) (hK : k ≤ K)

noncomputable def root (hk : 2 ≤ k) (hK : k ≤ K) (a : E → ℤ) (n : ℕ)
    (τ : Fin (n+1) → Ω) : Option (G.Packed k) :=
  let Z := Q.call Finset.univ k hk hK a (τ 0)
  let L := Q.descend n Z.left (k / 2) (Fin.tail τ)
  let R := Q.descend n Z.right (k - k / 2) (Fin.tail τ)
  (Z.join L R).map fun B => ⟨Z.left ∪ Z.right, B⟩

theorem root_exact {a : E → ℤ} (τ : Fin (n+1) → Ω) {B : G.Packed k}
    (hb : Q.root hk hK a n τ = some B) : B.Optimal a := by
  unfold root at hb
  obtain ⟨C,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  exact fun I hi => (Q.call Finset.univ k hk hK a (τ 0)).dominates I (Finset.subset_univ I) hi

theorem root_risk {a : E → ℤ} (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) (hn : k ≤ 2 ^ (n+1)) :
    Risk M (k-1) (fun τ => Q.root hk hK a n τ = none) := by
  have he : k - 1 = 1 + (k / 2 - 1 + (k - k / 2 - 1)) := by omega
  rw [he]
  apply Risk.fresh (Q.failures Finset.univ k hk hK a ha)
  intro x hx
  let Z := Q.call Finset.univ k hk hK a x
  have hz : Z.Legal := not_not.mp hx
  rw [pow_succ] at hn
  have hl := Q.descend_risk hA (by omega) (by omega) (n := n) (by omega) hz.1
  have hr := Q.descend_risk hA (by omega) (by omega) (n := n) (by omega) hz.2
  refine (hl.add hr).mono ?_
  intro τ ht
  simp only [root, Fin.tail_cons, Option.map_eq_none_iff] at ht
  exact (Z.join_none _ _).mp ht

/-- At most ceil(log₂ k) layers of random splits. -/
noncomputable def attempt (hk : 2 ≤ k) (hK : k ≤ K) (a : E → ℤ) :=
  Q.root hk hK a (Nat.clog 2 k - 1)

theorem attempt_risk {a : E → ℤ} (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Risk M (k-1) (fun τ => Q.attempt hk hK a τ = none) := by
  apply Q.root_risk hk hK hA ha
  rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)]
  exact Nat.le_pow_clog (by decide) _

/-- The stronger per-call exponent absorbs a union bound over all internal
nodes, even if the individual calls at the same depth are correlated. -/
theorem guarantee [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N b : ℕ} (hN : 2 ≤ N) (hb : 0 < b) (hkn : k ≤ N) (hM : M = N ^ (b + 1))
    {a : E → ℤ} (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (Q.attempt hk hK a) (Packed.Optimal a) (N ^ b) := by
  refine Restart.guarantee _ _ (hN.trans (Nat.le_pow hb))
    (fun τ _ h => Q.root_exact hk hK τ h) ?_
  subst M
  have h := Risk.iff_count.mp (Q.attempt_risk hk hK hA ha)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < N)
  rw [Nat.mul_assoc, ← pow_succ]
  refine h.trans ?_
  rw [Nat.mul_comm (k-1)]
  exact Nat.mul_le_mul_left _ (by omega)

end GraphicMI.LGraph.SplitOracle
