module

public import GraphicMI.ForestExchange

/-! A tree has a canonical set of edges between any two connected vertices.
An edge is on this path precisely when its fundamental cut separates the
vertices. We never choose a vertex ordering or exclude parallel labels. -/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} {G : LGraph V E} {T : Finset E}

/-- Choose one witnessing cut for each tree edge. -/
structure TreeCuts (G : LGraph V E) (T : Finset E) where
  tree : G.SpanningForest T
  color : E → V → Bool
  separates : ∀ i ∈ T, G.Cross (color i) i
  constant : ∀ i ∈ T, ∀ j ∈ T, j ≠ i → ¬ G.Cross (color i) j

noncomputable def treeCuts (ht : G.SpanningForest T) : TreeCuts G T := by
  classical
  have h : ∀ i, ∃ c, i ∈ T → G.Cross c i ∧ ∀ j ∈ T, j ≠ i → ¬ G.Cross c j := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨c,hc⟩ := ht.1 i hi
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => false, fun h => (hi h).elim⟩
  choose c hc using h
  exact ⟨ht, c, fun i hi => (hc i hi).1, fun i hi => (hc i hi).2⟩

namespace TreeCuts

variable (P : TreeCuts G T)

def path (x y : V) := T.filter fun i => P.color i x ≠ P.color i y

@[simp] theorem mem_path {i : E} {x y : V} :
    i ∈ P.path x y ↔ i ∈ T ∧ P.color i x ≠ P.color i y := Finset.mem_filter

@[simp] theorem path_self (x : V) : P.path x x = ∅ := by ext; simp

theorem path_comm (x y : V) : P.path x y = P.path y x := by
  ext; simp only [mem_path, ne_comm]

theorem path_edge {i : E} (hi : i ∈ T) : P.path (G.src i) (G.dst i) = {i} := by
  ext j
  rw [mem_path, Finset.mem_singleton]
  exact ⟨fun h => by_contra fun hne => P.constant j h.1 i hi (Ne.symm hne) h.2,
    by rintro rfl; exact ⟨hi, P.separates _ hi⟩⟩

/-- Cancel an extraneous cut by flipping it with a fundamental cut.
An induction on the number of tree edges still crossing the cut proves
that the path spans its endpoints. -/
private theorem eq_on_path {x y : V} (hj : G.Joined T x y)
    (c : V → Bool) (hc : ∀ e ∈ P.path x y, ¬ G.Cross c e) : c x = c y := by
  classical
  let bad (b : V → Bool) := T.filter (G.Cross b)
  suffices ∀ n : ℕ, ∀ b : V → Bool, (bad b).card = n →
      (∀ e ∈ P.path x y, ¬ G.Cross b e) → b x = b y by
    exact this _ c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hn hb
    by_cases hem : (bad b).Nonempty
    · obtain ⟨i, hi⟩ := hem
      obtain ⟨hit, hbi⟩ := Finset.mem_filter.mp hi
      have heq : P.color i x = P.color i y :=
        by_contra fun hne => hb _ ((P.mem_path).mpr ⟨hit,hne⟩) hbi
      let d := fun v => xor (b v) (P.color i v)
      have hsub : bad d ⊆ bad b := by
        intro j hj'
        obtain ⟨hjt, hd⟩ := Finset.mem_filter.mp hj'
        rw [show d = _ from rfl, G.cross_xor] at hd
        refine Finset.mem_filter.mpr ⟨hjt, ?_⟩
        by_cases hji : j = i
        · exact hji.symm ▸ hbi
        · exact by_contra fun hnot => hd (iff_of_false hnot (P.constant _ hit _ hjt hji))
      have hnot : i ∉ bad d := by
        intro hh
        have hcross := (Finset.mem_filter.mp hh).2
        change G.Cross (fun v => xor (b v) (P.color i v)) i at hcross
        rw [G.cross_xor] at hcross
        exact hcross (iff_of_true hbi (P.separates _ hit))
      have hlt := Finset.card_lt_card (show bad d ⊂ bad b from
        ⟨hsub, fun h => hnot (h hi)⟩)
      have he := ih _ (hlt.trans_eq hn) d rfl (by
        intro j hj' hd
        have hjt := (P.mem_path.mp hj').1
        exact hb _ hj' (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hjt,hd⟩))).2)
      unfold d at he
      rw [heq] at he
      cases hv : P.color i y <;> simp [hv] at he <;> exact he
    · exact G.joined_iff.mp hj b fun i hi hc' =>
        hem ⟨i, Finset.mem_filter.mpr ⟨hi,hc'⟩⟩

theorem joined_path {x y : V} (hj : G.Joined T x y) : G.Joined (P.path x y) x y :=
  G.joined_iff.mpr (P.eq_on_path hj)

theorem minimal {x y : V} {S : Finset E} (hs : S ⊆ T)
    (h : G.Joined S x y) : P.path x y ⊆ S := by
  intro i hi
  obtain ⟨hit, hne⟩ := P.mem_path.mp hi
  by_contra hn
  exact hne (G.joined_iff.mp h (P.color i) fun j hj =>
    P.constant _ hit _ (hs hj) (by rintro rfl; contradiction))

theorem fundamental [DecidableEq E] (e : E) : G.PathIn T e (P.path (G.src e) (G.dst e)) := by
  refine ⟨Finset.filter_subset _ _, (G.spans_iff _ _).mpr
      (P.joined_path ((G.spans_iff _ _).mp (P.tree.2 e))), ?_⟩
  intro g hg h
  exact Finset.notMem_erase _ _ ((P.minimal
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
    ((G.spans_iff _ _).mp h)) hg)

theorem nonempty {x y : V} (hj : G.Joined T x y) (hne : x ≠ y) :
    (P.path x y).Nonempty := by
  classical
  by_contra h
  have h' := P.joined_path hj
  rw [Finset.not_nonempty_iff_eq_empty.mp h] at h'
  have hh := G.joined_iff.mp h' (fun v => decide (v = y)) (by simp)
  simp [hne] at hh

theorem first_edge {x y : V} (hj : G.Joined T x y) (hne : x ≠ y) :
    ∃ i ∈ P.path x y, G.src i = x ∨ G.dst i = x := by
  classical
  by_contra! h
  have h' := G.joined_iff.mp (P.joined_path hj) (fun v => decide (v = x)) (by
    intro i hi
    simp [Cross, (h i hi).1, (h i hi).2])
  simp [Ne.symm hne] at h'

end TreeCuts
end GraphicMI.LGraph
