module

public import GraphicMI.Ram.Labelled
public import GraphicMI.OrderOptimum
public import GraphicMI.PriceSplit

/-!
# Why a scan in decreasing order verifies one side of a price split

For every positive threshold, the chosen edges of weight at least that
threshold span all input edges above it. This gives the prefix inequalities
for arbitrary real weights, with ties and nonpositive entries allowed.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM

variable {V E : Type*} {n m : ℕ} {G : LGraph V E} {H : LGraph (Fin n) (Fin m)}
  {v : Fin n ↪ V} {f : Fin m ↪ E}

namespace Presents

variable (h : Presents G H v f)
include h

theorem weighted (w : E → ℝ)
    (hsort : ∀ i j, i ≤ j → 0 < w (f j) → w (f j) ≤ w (f i))
    (hcover : ∀ x, 0 < w x → ∃ i, f i = x) :
    let S := ((selected H m).map f).filter fun e => 0 < w e
    G.Forest S ∧ ∀ T, G.Forest T → (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e := by
  classical
  intro S
  refine ⟨(h.spanning (selected_spanning H)).1.mono (Finset.filter_subset _ _), ?_⟩
  intro T hT
  let U := T.filter fun e => 0 < w e
  have hp : ∀ e ∈ U, 0 < w e := fun e he => (Finset.mem_filter.mp he).2
  have hu : G.Forest U := hT.mono (Finset.filter_subset _ _)
  have hub : (∑ e ∈ T, w e) ≤ ∑ e ∈ U, w e :=
    Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
      fun x hx hn => not_lt.mp (fun hpos => hn (Finset.mem_filter.mpr ⟨hx, hpos⟩))
  refine hub.trans (sum_le_of_prefix w ?_
    (.inr fun _ he => (Finset.mem_filter.mp he).2.le))
  intro t _
  apply G.card_le_of_cuts (hu.mono (Finset.filter_subset _ _)) G
  intro c hc e he
  obtain ⟨heU, hte⟩ := Finset.mem_filter.mp he
  obtain ⟨i, rfl⟩ := hcover e (hp e heU)
  have hspan := (selected_spec H (i.val + 1) i.isLt).2 i (by simp)
  apply h.spans hspan c
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨hki, hkeep⟩ := (selected_mem _ _ _).mp hk
  have hpos := hp _ heU
  have hle := hsort k i (Nat.le_of_lt_succ hki) hpos
  exact hc _ <| Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_map.mpr ⟨k, (selected_mem _ _ _).mpr ⟨k.isLt, hkeep⟩, rfl⟩,
      hpos.trans_le hle⟩, hte.trans hle⟩

theorem weighted_int (u : E → ℤ)
    (hsort : ∀ i j, i ≤ j → 0 < u (f j) → u (f j) ≤ u (f i))
    (hcover : ∀ x, 0 < u x → ∃ i, f i = x) :
    let S := ((selected H m).map f).filter fun e => 0 < u e
    G.Forest S ∧ ∀ T, G.Forest T → (∑ e ∈ T, u e) ≤ ∑ e ∈ S, u e := by
  have hw := h.weighted (fun x => (u x : ℝ))
    (fun i j hij hj => by exact_mod_cast hsort i j hij (by exact_mod_cast hj))
    (fun x hx => hcover x (by exact_mod_cast hx))
  simp only [Int.cast_pos] at hw
  exact ⟨hw.1, fun T ht => by exact_mod_cast hw.2 T ht⟩

end Presents

/-- Checking a candidate against the values returned by two one-sided
maximum-forest computations is necessary and sufficient. -/
theorem priceSplit_iff {W : Type*} {L : LGraph W E} {S T F : Finset E}
    {a u z : E → ℤ}
    (hs : G.Forest S ∧ ∀ J, G.Forest J → (∑ e ∈ J, u e) ≤ ∑ e ∈ S, u e)
    (ht : L.Forest T ∧ ∀ J, L.Forest J → (∑ e ∈ J, z e) ≤ ∑ e ∈ T, z e) :
    PriceSplit G.Forest L.Forest a F u z ↔
      G.Forest F ∧ L.Forest F ∧ (∀ e, u e + z e = a e) ∧
        (∑ e ∈ S, u e) = ∑ e ∈ F, u e ∧ (∑ e ∈ T, z e) = ∑ e ∈ F, z e := by
  constructor
  · intro h
    exact ⟨h.left, h.right, h.sum, le_antisymm (h.maxLeft S hs.1) (hs.2 _ h.left),
      le_antisymm (h.maxRight T ht.1) (ht.2 _ h.right)⟩
  · rintro ⟨h₁, h₂, ha, hu, hz⟩
    exact ⟨h₁, h₂, ha, fun J hJ => (hs.2 J hJ).trans_eq hu,
      fun J hJ => (ht.2 J hJ).trans_eq hz⟩

end GraphicMI.Ram
