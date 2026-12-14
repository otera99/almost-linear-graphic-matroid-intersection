module

public import GraphicMI.Graph
public import GraphicMI.ExchangeBasic

/-!
# Triangular exchanges in a labelled spanning forest

On a cut missed by the new forest, take a crossing removed edge of
greatest priority. The corresponding path crosses the cut only at that
edge, forcing the inserted edge to cross as well.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E R : Type*} [DecidableEq E] (G : LGraph V E)
  {S T C F : Finset E} {f : E → E} {path : E → Finset E}

theorem forest_of_spans_of_card (hT : G.Forest T)
    (hspan : ∀ i ∈ T, G.Spans S i) (hsize : S.card ≤ T.card) : G.Forest S := by
  intro e he
  by_contra h
  have hs : G.Spans (S.erase e) e := by
    intro c hc ce
    exact h ⟨c, ce, fun i hi hne => hc i (Finset.mem_erase.mpr ⟨hne, hi⟩)⟩
  have hlt := G.card_le_of_cuts hT G (S.erase e) (by
    intro c hc i hi
    apply hspan i hi c
    intro j hj
    by_cases hje : j = e
    · subst j; exact hs c hc
    · exact hc _ (Finset.mem_erase.mpr ⟨hje, hj⟩))
  exact (not_lt_of_ge (hsize.trans hlt)) (Finset.card_erase_lt_of_mem he)

/-- A minimal connection is the fundamental path when contained in a forest. -/
def PathIn (T : Finset E) (e : E) (P : Finset E) : Prop :=
  P ⊆ T ∧ G.Spans P e ∧ ∀ g ∈ P, ¬ G.Spans (P.erase g) e

theorem path_exists {e : E} (h : G.Spans T e) :
    ∃ P, G.PathIn T e P := by
  classical
  let candidates := T.powerset.filter fun P => G.Spans P e
  have ht : T ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨P, hp, hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨T, ht⟩
  obtain ⟨hpT, he⟩ := Finset.mem_filter.mp hp
  have hs := Finset.mem_powerset.mp hpT
  refine ⟨P, hs, he, ?_⟩
  intro g hg hbad
  exact (not_lt_of_ge (hmin (P.erase g) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs), hbad⟩)))
    (Finset.card_erase_lt_of_mem hg)

theorem PathIn.tree_label {G : LGraph V E} {P : Finset E} {e g : E}
    (hp : G.PathIn T e P) (ht : G.Forest T) (he : e ∈ T) (hg : g ∈ P) : g = e := by
  have hem : e ∈ P := by
    by_contra hn
    obtain ⟨c, hce, hc⟩ := ht e he
    exact hp.2.1 c (fun i hi => hc i (hp.1 hi) (by rintro rfl; contradiction)) hce
  by_contra hne
  exact hp.2.2 _ hg (fun c hc => hc e (Finset.mem_erase.mpr ⟨Ne.symm hne, hem⟩))

theorem PathIn.cross_of_unique {G : LGraph V E} {P : Finset E} {e g : E} {c : V → Bool}
    (hp : G.PathIn T e P) (hg : g ∈ P) (hcg : G.Cross c g)
    (hrest : ∀ i ∈ P, i ≠ g → ¬ G.Cross c i) : G.Cross c e := by
  have hn := hp.2.2 g hg
  unfold Spans at hn
  obtain ⟨d, hd⟩ := not_forall.mp hn
  obtain ⟨hd0, hde⟩ := Classical.not_imp.mp hd
  have hdg : G.Cross d g := by
    by_contra hn'
    apply hde
    apply hp.2.1 d
    intro i hi
    by_cases h : i = g
    · exact h.symm ▸ hn'
    · exact hd0 i (Finset.mem_erase.mpr ⟨h, hi⟩)
  have same (i : E) (hi : i ∈ P) : ¬ G.Cross (fun v => xor (c v) (d v)) i := by
    rw [G.cross_xor, not_not]
    by_cases h : i = g
    · subst i; exact iff_of_true hcg hdg
    · exact iff_of_false (hrest i hi h) (hd0 _ (Finset.mem_erase.mpr ⟨h, hi⟩))
  have h := hp.2.1 _ same
  rw [G.cross_xor, not_not] at h
  exact h.mpr (not_not.mp hde)

/-- Lemma 19 in triangular form. Identity exchanges are allowed. -/
theorem triangular_exchange (hT : G.SpanningForest T)
    (hp : ∀ e ∈ C, G.PathIn T e (path e)) (hf : ∀ e ∈ C, f e ∈ path e)
    (hinj : Set.InjOn f (C : Set E)) (ord : E → ℕ)
    (hord : ∀ e ∈ C, ∀ i ∈ C, i ≠ e → f i ∈ path e → ord e < ord i) :
    G.SpanningForest (exchanged T C f) := by
  classical
  have hsub : C.image f ⊆ T := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (hp e he).1 (hf e he)
  have hsize : (exchanged T C f).card ≤ T.card := by
    have h := Finset.card_union_le (T \ C.image f) C
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn hinj] at h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hle
    unfold exchanged
    omega
  have hcut (c : V → Bool) (hc : ∀ i ∈ exchanged T C f, ¬ G.Cross c i) :
      ∀ i ∈ T, ¬ G.Cross c i := by
    have removed (x : E) (hx : x ∈ T) (hx' : G.Cross c x) : x ∈ C.image f := by
      by_contra h
      exact hc x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)) hx'
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (removed x hx hx')
    let D := C.filter fun j => G.Cross c (f j)
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image D ord
      ⟨i, Finset.mem_filter.mpr ⟨hi, hx'⟩⟩
    obtain ⟨heC, hfe⟩ := Finset.mem_filter.mp he
    apply hc e (Finset.mem_union_right _ heC)
    apply (hp e heC).cross_of_unique (hf e heC) hfe
    intro y hy hne hcy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (removed y ((hp e heC).1 hy) hcy)
    exact (not_lt_of_ge (hmax j (Finset.mem_filter.mpr ⟨hj, hcy⟩)))
      (hord e heC j hj (fun h => hne (congrArg f h)) hy)
  have hall : ∀ e, G.Spans (exchanged T C f) e :=
    fun e c hc => hT.2 e c (hcut c hc)
  exact ⟨G.forest_of_spans_of_card hT.1 (fun e _ => hall e) hsize, hall⟩

/-- Apply the order obtained from the two signs of a centroid region. -/
theorem class_spanning (hT : G.SpanningForest T)
    (hp : ∀ e ∈ F, G.PathIn T e (path e)) (H : ExchangeGeometry R F f path)
    (hinj : Set.InjOn f (F : Set E)) {K : ℕ} (hK : 0 < K)
    (hl : ∀ e ∈ F, 2 * (H.level (H.region e) + 1) ≤ K) (j : Fin K) :
    G.SpanningForest (exchanged T (exchangeClass F (H.tag hK) j) f) := by
  obtain ⟨ord, h⟩ := H.triangular hK hl j
  have hs := exchangeClass_subset F (H.tag hK) j
  exact G.triangular_exchange hT (fun e he => hp e (hs he))
    (fun e he => H.assigned e (hs he)) (fun _ h₁ _ h₂ => hinj (hs h₁) (hs h₂)) ord h

end GraphicMI.LGraph
