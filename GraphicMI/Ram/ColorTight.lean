module

public import GraphicMI.Arboricity
public import GraphicMI.Blocks
public import GraphicMI.CentroidOrder

/-!
# A tight component containing every specified omitted edge

A maximum lower packing suffices for witness construction. Its rank
certificate is used only in the proof. The algorithm needs the actual
color classes and any one uncolored edge.
-/

@[expose] public section
namespace GraphicMI.LGraph.Blocks

variable {V E : Type*} {G : LGraph V E} {k : ℕ} {I : Finset E}
    [DecidableEq E] (B : G.Blocks k I)

theorem sum_inter (J : Finset E) :
    (I ∩ J).card = ∑ i, (B.assign i ∩ J).card := by
  have he : I ∩ J = Finset.univ.biUnion (fun i => B.assign i ∩ J) := by
    ext e
    simp only [Finset.mem_inter,B.covers,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨⟨i,hi⟩,h⟩ => ⟨i,hi,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  rw [he]
  exact Finset.card_biUnion (fun _ _ _ _ hij =>
    (B.separate hij).mono Finset.inter_subset_left Finset.inter_subset_left)

theorem at_rank (J : Finset E) (i : Fin k) :
    (B.assign i ∩ J).card ≤ G.rank J := by
  rw [← G.rank_forest ((B.independent i).mono
    (show B.assign i ∩ J ⊆ B.assign i from Finset.inter_subset_left))]
  exact G.rank_mono Finset.inter_subset_right

structure Tight (J : Finset E) : Prop where
  missing : ∀ e, e ∉ I → e ∈ J
  spans : ∀ i, ∀ e ∈ J, G.Spans (B.assign i ∩ J) e

variable [Fintype E]

theorem tight_of_maximum (hm : G.MaximumPacking k I) : ∃ J, B.Tight J := by
  obtain ⟨J,hJ⟩ := G.packing_certificate hm.1 hm.2
  have h₁ : (I \ J).card ≤ (Finset.univ \ J).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ I) (Finset.Subset.refl J))
  have h₂ : (I ∩ J).card ≤ k * G.rank J := by
    rw [B.sum_inter J]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => B.at_rank J i)
  have he := Finset.card_sdiff_add_card_inter I J
  rw [←Finset.card_univ,←Finset.card_sdiff_of_subset (Finset.subset_univ J)] at hJ
  have hz : Finset.univ \ J = I \ J :=
    (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_subset_sdiff (Finset.subset_univ I) (Finset.Subset.refl J))
      (show (Finset.univ \ J).card ≤ (I \ J).card by omega)).symm
  have ha : (I ∩ J).card = k * G.rank J := by omega
  rw [B.sum_inter J] at ha
  have heq : (∑ i, (B.assign i ∩ J).card) = ∑ _ : Fin k, G.rank J := by simpa using ha
  have hs := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => B.at_rank J i)).mp heq
  refine ⟨J,?_,?_⟩
  · intro e he
    by_contra hj
    exact he (Finset.mem_sdiff.mp (hz ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ e,hj⟩ :
      e ∈ I \ J)).1
  · intro i e hj
    by_contra h
    have hf := ((B.independent i).mono Finset.inter_subset_left).insert_of_not_spans h
    have hn : e ∉ B.assign i ∩ J := fun he => h fun _ hc => hc _ he
    have hr := G.rank_mono (Finset.insert_subset hj
      (show B.assign i ∩ J ⊆ J from Finset.inter_subset_right))
    rw [G.rank_forest hf,Finset.card_insert_of_notMem hn,hs i (Finset.mem_univ i)] at hr
    omega

omit [Fintype E] in
theorem Tight.joined {B : G.Blocks k I} {J : Finset E} (h : B.Tight J) (i : Fin k) {x y : V}
    (hj : G.Joined J x y) : G.Joined (B.assign i ∩ J) x y :=
  G.joined_iff.mpr fun c hc => G.joined_iff.mp hj c (fun e he => h.spans i e he c hc)

end GraphicMI.LGraph.Blocks
