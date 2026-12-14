module

public import GraphicMI.Ram.ColorTight

/-!
# From traversal times to predecessor paths in a forest

Every vertex in the root component other than the root has some earlier
neighbor. In a forest, *any* earlier neighbor stays inside every connected
subtree containing both the root and the vertex.
-/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E : Type*} {G : LGraph V E} {T S : Finset E} {x y z : V} {d : V → ℕ}

def Earlier (G : LGraph V E) (T : Finset E) (d : V → ℕ) (z y : V) :=
  G.Adjacent T z y ∧ d y < d z

def Discovery (G : LGraph V E) (T : Finset E) (x : V) (d : V → ℕ) :=
  ∀ z, G.Joined T x z → z ≠ x → ∃ y, G.Earlier T d z y

theorem Adjacent.joined (h : G.Adjacent T z y) : G.Joined T z y := by
  obtain ⟨e,he,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .edge e he
  · exact .symm (.edge e he)

theorem joined_mono (h : G.Joined S x z) (hs : S ⊆ T) : G.Joined T x z :=
  G.joined_iff.mpr fun c hc => G.joined_iff.mp h c (fun e he => hc e (hs he))

theorem Discovery.closed (h : G.Discovery T x d)
    {p : V → Prop} (hc : ∀ z y, p z → G.Earlier T d z y → p y ∧ G.Joined S z y)
    (hz : G.Joined T x z) (hp : p z) : G.Joined S x z := by
  have go (a : ℕ) (z : V) (ha : d z ≤ a) (hz : G.Joined T x z) (hp : p z) :
      G.Joined S x z := by
    induction a using Nat.strong_induction_on generalizing z with
    | ind a ih =>
      by_cases he : z = x
      · subst z; exact .refl x
      obtain ⟨y,he⟩ := h z hz he
      obtain ⟨hy,hs⟩ := hc z y hp he
      exact (ih (d y) (he.2.trans_le ha) y le_rfl (hz.trans he.1.joined) hy).trans hs.symm
  exact go (d z) z le_rfl hz hp

theorem Discovery.before (h : G.Discovery T x d) (hj : G.Joined T x y) (hd : d y < d z) :
    G.Joined (T.filter fun e => d (G.src e) < d z ∧ d (G.dst e) < d z) x y := by
  refine h.closed (p := fun i => d i < d z) ?_ hj hd
  intro a b ha he
  have hb := he.2.trans ha
  refine ⟨hb,Adjacent.joined ?_⟩
  obtain ⟨e,he,h⟩ := he.1
  refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,h⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩

theorem Discovery.inside (h : G.Discovery T x d) (hf : G.Forest T) (hs : S ⊆ T)
    (hj : G.Joined S x z) (he : G.Earlier T d z y) : G.Joined S x y := by
  have hb := h.before ((joined_mono hj hs).trans he.1.joined) he.2
  obtain ⟨e,ht,hu⟩ := he.1
  suffices e ∈ S from hj.trans (Adjacent.joined ⟨e,this,hu⟩)
  by_contra hbad
  obtain ⟨c,hc,hn⟩ := hf e ht
  have hz := G.joined_iff.mp hj c (fun i hi => hn i (hs hi) (by rintro rfl; contradiction))
  have hy := G.joined_iff.mp hb c (by
    intro i hi
    obtain ⟨ht,ha,hb⟩ := Finset.mem_filter.mp hi
    apply hn _ ht
    rintro rfl
    rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega)
  apply hc
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hz.symm.trans hy
  · exact hy.symm.trans hz

theorem Discovery.count [Fintype V] [DecidableEq V] [Fintype E]
    (h : G.Discovery T x d) (hf : G.Forest T) (U : Finset V)
    (hc : ∀ z ∈ U, ∀ y, G.Earlier T d z y → y ∈ U)
    (hj : ∀ z ∈ U, G.Joined T x z) [DecidableEq E] :
    U.card - 1 ≤ (T ∩ G.internal U).card := by
  let S := T ∩ G.internal U
  have hu : U ⊆ G.part S x := by
    intro z hz
    refine G.mem_part.mpr (h.closed (p := fun i => i ∈ U) ?_ (hj z hz) hz)
    intro a b ha he
    have hb := hc a ha b he
    obtain ⟨e,ht,h⟩ := he.1
    refine ⟨hb,Adjacent.joined ⟨e,Finset.mem_inter.mpr ⟨ht,G.mem_internal.mpr ?_⟩,h⟩⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  have hf' : G.Forest S := hf.mono Finset.inter_subset_left
  refine (Nat.sub_le_sub_right (Finset.card_le_card hu) 1).trans ?_
  rw [← G.part_card_of_spanning x (Finset.Subset.refl S) hf' (fun e he c hc => hc _ he)]
  exact Finset.card_filter_le _ _

end GraphicMI.LGraph
