module

public import GraphicMI.Ram.CentroidRegion
public import GraphicMI.Ram.CentroidLists
public import GraphicMI.Ram.CentroidCost

/-! The linked RAM procedure writes the exact rows of the compact
hierarchy. Its instruction bound sums over disjoint components. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Region

open LGraph TreeCuts Search Dfs

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {K : Selector G T} {P : TreeCuts G T} {key : Fin n → Fin n} {i : ℕ}
  (D : Darts n m k) (inc : Columns.Inc n m) (a : Median.Counts n) (t : Layer n m)

theorem matches_emit (h : Classes ((K.hierarchy P).block i) key) (hs : ByHead K)
    (p : Fin n) (hp : key p = p) :
    let U := (K.hierarchy P).block i p
    rows D U (K.seed U p) p key K.adj inc a t =
      Indexed.emit some K.adj inc t (block key K.adj p) := by
  let H := K.hierarchy P
  let U := H.block i p
  let b := block key K.adj p
  have hi (x) : key x = p ↔ x ∈ U := by simpa only [hp] using h.mem p x
  obtain ⟨_,hb,_,hf⟩ := h.details K.adj p
  rw [hp] at hb hf
  have ho := (h.order hs p).1
  rw [hp] at ho
  have hw := congrArg Search.State.pairs
    (Indexed.walk_eq b.localId K.adj hb (budget K.adj U)
      (Indexed.start b.localId K.adj (H.root i p)))
  rw [Indexed.start_eq _ _ hb (H.root_mem i p)] at hw
  have he : (fun x => (b.localId x).isSome) = Dfs.region key p := by
    funext x
    exact Bool.eq_iff_iff.mpr ((hb.mem x).trans (by simp [Dfs.region,hi,U,H]))
  rw [he] at hw
  have hw' : (Indexed.discovery K.adj b).2 =
      (Search.run K.adj (Dfs.region key p) (budget K.adj U) (Search.init K.adj (H.root i p))).pairs := by
    change (Indexed.walk b.localId K.adj b.fuel
      (Indexed.start b.localId K.adj (Indexed.discovery K.adj b).1)).pairs = _
    rw [show b.fuel = _ from hf,show (Indexed.discovery K.adj b).1 = _ from ho]
    exact hw
  dsimp only [rows,second,Indexed.emit]
  rw [pick_eq D _ _ _ _ K hi,Dfs.walk_state,ho,show (Indexed.discovery K.adj (block key K.adj p)).2 =
    _ from hw']
  rfl

theorem cost_layer {part : Fin n → Finset (Fin n)} (h : Classes part key)
    (adj : Fin n → List (Fin n)) :
    (∑ p ∈ (reps key).toFinset, cost (part p) adj) ≤
      520 * budget adj Finset.univ + 616 * n := by
  let R := (reps key).toFinset
  have hh : R.card ≤ n := R.card_le_univ.trans_eq (by simp)
  have hc : (∑ p ∈ R, (part p).card) = n := by
    rw [← Finset.card_biUnion h.disjoint,h.all,Finset.card_univ,Fintype.card_fin]
  have hb : (∑ p ∈ R, budget adj (part p)) = budget adj Finset.univ := by
    have hsum : budget adj (R.biUnion part) = ∑ p ∈ R, budget adj (part p) :=
      Finset.sum_biUnion h.disjoint
    rw [← hsum,h.all]
  unfold cost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      hc,hb,Finset.sum_const,smul_eq_mul]
  unfold R at hh
  omega

theorem cost_compact {part : Fin n → Finset (Fin n)} (h : Classes part key)
    {f : Vector ℕ m} (hf : CentroidRoots.Lists f T) (hn : n ≤ 2*m) :
    (∑ p ∈ (reps key).toFinset, cost (part p) (chooseOrder G hf).adj) ≤ 2272*m := by
  refine (cost_layer h _).trans ?_
  have hs : budget (chooseOrder G hf).adj Finset.univ ≤ 2*m :=
    (build_budget G (treeLabels f)).trans_le (Nat.mul_le_mul_left 2 (treeLabels_length f))
  omega

end GraphicMI.Ram.CentroidRoots.Region
