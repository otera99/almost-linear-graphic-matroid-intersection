module

public import GraphicMI.TreePath

/-! Branches of a rooted tree, defined from the first label on a path. -/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E : Type*} {G : LGraph V E} {T : Finset E}

def Incident (G : LGraph V E) (x : V) (i : E) := G.src i = x ∨ G.dst i = x

namespace TreeCuts

variable (P : TreeCuts G T) {c x y z : V} {i j : E}

/-- A cut constant on the path takes its starting value on every path vertex. -/
theorem constant_on_path (hj : G.Joined T x y) (h : i ∈ P.path x y)
    (hz : G.Incident z i) (b : V → Bool) (hb : ∀ k ∈ P.path x y, ¬ G.Cross b k) :
    b x = b z := by
  obtain ⟨hit, hxy⟩ := P.mem_path.mp h
  let f v := if b v = b x then P.color i v else false
  have hby := G.joined_iff.mp (P.joined_path hj) b hb
  by_contra hne
  have hh := G.joined_iff.mp (P.joined_path hj) f (by
    intro k hk
    have he : b (G.src k) = b (G.dst k) := not_not.mp (hb k hk)
    change ¬ (f (G.src k) ≠ f (G.dst k))
    apply not_not.mpr
    by_cases hki : k = i
    · subst k
      have he' : b (G.dst i) ≠ b x := by
        rcases hz with h | h <;> subst z
        · exact fun hn => hne (he.trans hn).symm
        · exact Ne.symm hne
      simp [f, he, he']
    · have hc : P.color i (G.src k) = P.color i (G.dst k) :=
        not_not.mp (P.constant i hit k (P.mem_path.mp hk).1 hki)
      simp only [f, he, hc])
  apply hxy
  simpa [f, ← hby] using hh

theorem joined_of_mem_path (hj : G.Joined T x y) (h : i ∈ P.path x y)
    (hz : G.Incident z i) : G.Joined T x z := by
  apply G.joined_iff.mpr
  intro b hb
  exact P.constant_on_path hj h hz b fun k hk => hb k (P.mem_path.mp hk).1

theorem path_prefix (hj : G.Joined T x y) (h : i ∈ P.path x y)
    (hz : G.Incident z i) : P.path x z ⊆ P.path x y := by
  apply P.minimal (Finset.filter_subset _ _)
  exact G.joined_iff.mpr (P.constant_on_path hj h hz)

theorem first_unique (hj : G.Joined T x y) (hi : i ∈ P.path x y)
    (hxi : G.Incident x i) (hj' : j ∈ P.path x y) (hxj : G.Incident x j) : i = j := by
  classical
  by_contra hne
  obtain ⟨hiT,hi'⟩ := P.mem_path.mp hi
  obtain ⟨hjT,hj''⟩ := P.mem_path.mp hj'
  let f v := decide (P.color i x ≠ P.color i v ∧ P.color j x ≠ P.color j v)
  have h := G.joined_iff.mp hj f (by
    intro k hk
    change ¬ (f (G.src k) ≠ f (G.dst k))
    apply not_not.mpr
    by_cases hki : k = i
    · subst k
      have h : P.color j (G.src i) = P.color j (G.dst i) :=
        not_not.mp (P.constant j hjT i hiT hne)
      rcases hxi with h' | h' <;> subst x <;> simp [f, h]
    · have he : P.color i (G.src k) = P.color i (G.dst k) :=
        not_not.mp (P.constant i hiT k hk hki)
      by_cases hkj : k = j
      · subst k
        rcases hxj with h' | h' <;> subst x <;> simp [f, he]
      · have he' : P.color j (G.src k) = P.color j (G.dst k) :=
          not_not.mp (P.constant j hjT k hk hkj)
        simp only [f, he, he'])
  simp [f, hi', hj''] at h

open Classical in
noncomputable def branch (x y : V) : Option E :=
  if h : ∃ i ∈ P.path x y, G.Incident x i then some h.choose else none

theorem branch_iff (hj : G.Joined T x y) :
    P.branch x y = some i ↔ i ∈ P.path x y ∧ G.Incident x i := by
  unfold branch
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,
      fun hi => P.first_unique hj h.choose_spec.1 h.choose_spec.2 hi.1 hi.2⟩
  next h => exact iff_of_false (by simp) (fun hi => h ⟨i, hi⟩)

theorem branch_none (hj : G.Joined T x y) : P.branch x y = none ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := P.first_edge hj hne
    rw [(P.branch_iff hj).mpr hi] at h
    contradiction
  · rintro rfl
    simp [branch]

theorem branch_vertex (hj : G.Joined T c x) (h : i ∈ P.path c x)
    (hz : G.Incident z i) (hne : c ≠ z) : P.branch c z = P.branch c x := by
  have hcz := P.joined_of_mem_path hj h hz
  obtain ⟨k,hk,hkx⟩ := P.first_edge hcz hne
  exact ((P.branch_iff hcz).mpr ⟨hk,hkx⟩).trans
    ((P.branch_iff hj).mpr ⟨P.path_prefix hj h hz hk,hkx⟩).symm

theorem disjoint_of_branch (hx : G.Joined T c x) (hy : G.Joined T c y)
    (hne : P.branch c x ≠ P.branch c y) : Disjoint (P.path c x) (P.path c y) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨z,hz,hne'⟩ : ∃ z, G.Incident z i ∧ c ≠ z := by
    by_cases h : c = G.src i
    · refine ⟨G.dst i, Or.inr rfl, ?_⟩
      intro h'
      exact P.separates _ (P.mem_path.mp hi).1 (congrArg _ (h.symm.trans h'))
    · exact ⟨G.src i, Or.inl rfl, h⟩
  exact hne ((P.branch_vertex hx hi hz hne').symm.trans (P.branch_vertex hy hj hz hne'))

theorem path_split (hx : G.Joined T c x) (hy : G.Joined T c y)
    (hne : P.branch c x ≠ P.branch c y) (i : E) :
    i ∈ P.path x y ↔ i ∈ P.path x c ∨ i ∈ P.path y c := by
  have hd : i ∈ P.path c x → i ∈ P.path c y → False :=
    fun hi => Finset.disjoint_left.mp (P.disjoint_of_branch hx hy hne) hi
  simp only [mem_path] at hd ⊢
  cases h : P.color i c <;> cases h' : P.color i x <;> cases h'' : P.color i y <;>
    simp_all

end TreeCuts
end GraphicMI.LGraph
