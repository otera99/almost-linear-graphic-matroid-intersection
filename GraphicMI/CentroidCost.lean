module

public import GraphicMI.CentroidAssembly
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Work of the sequential hierarchy program

We count the same elementary scans as in `CentroidWork`. This includes
the actual descriptors produced by each grouping pass, and charges
construction of the final unused child schedule. Numbering the active
support and supplying the initial components and the seed order are
inputs to this bound.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed.Assembly

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {m N : ℕ}
  [DecidableEq V] (inc : V → List (V × E)) (adj : V → List V)

def blockSum (bs : List (Block V)) := (bs.map (blockWork inc adj)).sum

def bucketSum (bs : List (Block V)) := (bs.map (fun b => 2*b.n + b.fuel)).sum

theorem buckets_le (bs : List (Block V)) : bucketSum bs ≤ blockSum inc adj bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    change 2*b.n + b.fuel + bucketSum bs ≤ blockWork inc adj b + blockSum inc adj bs
    apply Nat.add_le_add _ ih
    unfold blockWork
    dsimp only
    omega

variable [Fintype V] [DecidableEq E] {P : TreeCuts G T}
  {slot : V → Option (Fin m)} {z : Rows V E m N}
  {seeds : Level N → V → V} {vs : List V} {inc}

theorem children_le (h : Accurate slot z P)
    (hs : Numbering slot (endpoints G T))
    (he : ∀ x, (inc x).map Prod.fst = build G T.toList x)
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hd : Seeds seeds P) (i : Level N) :
    blockSum inc (build G T.toList)
      (Grouping.schedule slot (childKey slot z G i) (seeds i) (build G T.toList) vs)
        ≤ 40 * T.card := by
  let key := childKey slot z G i
  let a := build G T.toList
  let s := Grouping.run slot key vs
  let make := Grouping.make slot key (seeds i) a s
  let reps := vs.filter (fun p => decide (key p = p))
  let part := P.hierarchy.block (i.val+1)
  let charge := fun U : Finset V => 12 * U.card + 8 * budget a U
  have hv := Grouping.run_valid slot key hs (fun _ hx => h.key_active i hx) vs hn
    (fun v => (hm v).mp)
  have rep (p) (hp : p ∈ reps.toFinset) : p ∈ endpoints G T ∧ key p = p := by
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact ⟨(hm p).mp h₁, of_decide_eq_true h₂⟩
  have ready (p) (hp : p ∈ reps.toFinset) : Ready a (part p) (make p) := by
    obtain ⟨hx,hfix⟩ := rep p hp
    have hh : Ready a (part p) (make (key p)) := by
      obtain ⟨hu, hc, hidx⟩ := h.child_groups hs i vs hn hm p hx
      refine ⟨hc, hidx, ?_, ?_⟩
      · intro y
        change (part p).toList.headD y = seeds i (key p)
        rw [hfix]
        exact hd i p y
      · unfold part budget
        rw [← hu]
        exact (List.sum_toFinset _ (hv.nodup _)).symm
    rw [hfix] at hh
    exact hh
  have hi : Set.InjOn part reps.toFinset := by
    intro p hp q hq h₁
    have hm : p ∈ part q := h₁ ▸ (P.hierarchy.mem_block (i.val+1) p : p ∈ part p)
    exact (rep p hp).2.symm.trans (((h.key_iff i q p).mpr hm).trans (rep q hq).2)
  have hsub : reps.toFinset.image part ⊆ P.regions (i.val+1) := by
    intro U hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (rep p hp).1
  have hdis := P.regions_disjoint (i.val+1)
  have hs' : (∑ U ∈ P.regions (i.val+1), U.card) = (endpoints G T).card :=
    (Finset.card_biUnion hdis).symm.trans (congrArg Finset.card (P.regions_union _))
  have ha : (∑ U ∈ P.regions (i.val+1), budget a U) ≤ 2 * T.card := by
    have hu : budget a ((P.regions (i.val+1)).biUnion id) =
        ∑ U ∈ P.regions (i.val+1), budget a U := Finset.sum_biUnion hdis
    rw [← hu]
    exact (budget_mono a (Finset.subset_univ _)).trans_eq
      ((build_budget G T.toList).trans (by rw [Finset.length_toList]))
  change ((reps.map make).map (blockWork inc a)).sum ≤ _
  rw [List.map_map, ← List.sum_toFinset _ (show reps.Nodup from hn.filter _)]
  calc
    _ ≤ ∑ p ∈ reps.toFinset, charge (part p) :=
        Finset.sum_le_sum (fun p hp => blockWork_bound inc P he (i.val+1) p (ready p hp))
    _ = ∑ U ∈ reps.toFinset.image part, charge U := (Finset.sum_image hi).symm
    _ ≤ ∑ U ∈ P.regions (i.val+1), charge U := Finset.sum_le_sum_of_subset hsub
    _ ≤ 40 * T.card := by
      unfold charge
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs']
      have := support_size G T
      omega

theorem run_blocks_le (hs : Numbering slot (endpoints G T))
    (hi : Labelled G T inc) (he : ∀ x, (inc x).map Prod.fst = build G T.toList x)
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hd : Seeds seeds P) {j : ℕ} (hj : j ≤ 1 + Nat.clog 2 (2*N)) :
    blockSum inc (build G T.toList)
      (run G slot (build G T.toList) inc vs seeds (descriptors P 0) j).blocks
        ≤ 48 * T.card := by
  cases j with
  | zero =>
    exact (Nat.le_add_left _ _).trans (levelWork_bound inc P he 0)
  | succ j =>
    have hlt := Nat.lt_of_succ_le hj
    let i : Level N := ⟨j,hlt⟩
    let t := run G slot (build G T.toList) inc vs seeds (descriptors P 0) j
    let a := level slot (build G T.toList) inc t.blocks
    have hv := run_spec _ hs hi hn hm hd (schedule_zero P) (Nat.le_of_lt hlt)
    obtain ⟨z, hz, heq⟩ := extend (i := i) hs (hv.blocks.level_spec hs hi)
    have hk : rowKey G slot a = childKey slot z G i := by
      funext x
      simp only [rowKey, childKey, sideAt, read, heq]
      rfl
    rw [run, dite_eq_left hlt]
    change blockSum inc _ (Grouping.schedule slot (rowKey G slot a) _ _ _) ≤ _
    rw [hk]
    exact (children_le hz hs he hn hm hd i).trans (Nat.mul_le_mul_right _ (by decide))

/-- At each round reserve four passes over the global row (including
initialization), two for initializing the group arrays, and four scans
for reverse, fold, filter and map. Bucket length sums are computed only
for representatives. The expressions indexed by `j` refer to states in
the single execution trace of `run`. -/
def passWork (G : LGraph V E) (slot : V → Option (Fin m)) (inc : V → List (V × E))
    (vs : List V) (seeds : Level N → V → V) (bs : List (Block V)) (j : ℕ) :=
  let t := run G slot adj inc vs seeds bs
  6 * m + 4 * vs.length + blockSum inc adj (t j).blocks + bucketSum (t (j+1)).blocks

theorem pass_le (hs : Numbering slot (endpoints G T)) (hsz : m = (endpoints G T).card)
    (hi : Labelled G T inc) (he : ∀ x, (inc x).map Prod.fst = build G T.toList x)
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hd : Seeds seeds P) {j : ℕ} (hj : j < 1 + Nat.clog 2 (2*N)) :
    passWork (build G T.toList) G slot inc vs seeds (descriptors P 0) j ≤ 116 * T.card := by
  have hl : vs.length = m := by
    rw [← List.toFinset_card_of_nodup hn, hsz]
    exact congrArg Finset.card (Finset.ext fun x => List.mem_toFinset.trans (hm x))
  have h₁ := run_blocks_le hs hi he hn hm hd (Nat.le_of_lt hj)
  have h₂ := (buckets_le inc (build G T.toList) _).trans
    (run_blocks_le hs hi he hn hm hd (Nat.succ_le_of_lt hj))
  have := support_size G T
  rw [← Nat.add_one] at h₂
  unfold passWork
  dsimp only
  omega

variable [Fintype E] (P)

/-- The implementation uses the supplied active-support ordering and
initial components. The reference order fixes the same trajectory as
`P.hierarchy` when there are several valid medians. -/
noncomputable def work (N : ℕ) :=
  let L := 1 + Nat.clog 2 (2 * N)
  let slot := numbering (endpoints G T)
  let inc := get slot [] (labelled slot G T.toList)
  let vs := (endpoints G T).toList
  20 * T.card + (∑ j ∈ Finset.range L,
    passWork (build G T.toList) G slot inc vs (reference P N) (descriptors P 0) j) +
    (2 * L + 8) * Fintype.card E + 4 * L

theorem work_le (N : ℕ) :
    work P N ≤ 146 * (1 + Nat.clog 2 (2 * N)) * (Fintype.card E + 1) := by
  let L := 1 + Nat.clog 2 (2 * N)
  let slot := numbering (endpoints G T)
  let inc := get slot [] (labelled slot G T.toList)
  let f := passWork (build G T.toList) G slot inc (endpoints G T).toList
    (reference P N) (descriptors P 0)
  obtain ⟨hi,he⟩ := labelled_correct _ (numbering_spec (endpoints G T))
  have h : (∑ j ∈ Finset.range L, f j) ≤ L * (116 * T.card) := by
    refine (Finset.sum_le_sum (s := Finset.range L) (g := fun _ => 116 * T.card)
      (fun j hj => pass_le (numbering_spec _) rfl hi he (Finset.nodup_toList _)
        (fun _ => Finset.mem_toList) (reference_spec P N) (Finset.mem_range.mp hj))).trans_eq ?_
    simp
  have h₀ := T.card_le_univ
  have h₁ := Nat.mul_le_mul_left L h₀
  have h₂ : Fintype.card E ≤ L * Fintype.card E := Nat.le_mul_of_pos_left _ (by unfold L; omega)
  change 20 * T.card + (∑ j ∈ Finset.range L, f j) +
    (2 * L + 8) * Fintype.card E + 4 * L ≤ 146 * L * (Fintype.card E + 1)
  rw [Nat.mul_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  rw [Nat.mul_left_comm] at h
  omega

end GraphicMI.LGraph.TreeCuts.Search.Indexed.Assembly

namespace GraphicMI.LGraph

open TreeCuts.Search.Indexed

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : LGraph V E} {K M A : ℕ}

noncomputable def Query.assemblies (G : LGraph V E) {t : ℕ} (q : Query E Ω K)
    (states : Fin t → ScaledState (G.subgraph q.edges) (G.subgraph q.edges)) :=
  ∑ i, (Assembly.work ((G.subgraph q.edges).treeCuts (states i).1.property) K +
    Assembly.work ((G.subgraph q.edges).treeCuts (states i).2.property) K)

/-- Both sides are built afresh in every round. Charge repeated, empty
and unsuccessful requests too. The chosen state trajectories are arbitrary. -/
theorem SplitOracle.assembly_work [Fintype Ω] (Q : G.SplitOracle Ω K M A)
    (n : ℕ) (S : Finset E) (k : ℕ) (a : E → ℤ) (τ : Fin n → Ω) {t : ℕ}
    (states : ∀ q : Query E Ω K, Fin t → ScaledState (G.subgraph q.edges) (G.subgraph q.edges)) :
    ((Q.trace n S k a τ).map fun q => q.assemblies G (states q)).sum ≤
      292 * (1 + Nat.clog 2 (2 * K)) * t * (n * S.card + (k - 1)) := by
  let L := 1 + Nat.clog 2 (2 * K)
  let B := 292 * L * t
  have one (q : Query E Ω K) : q.assemblies G (states q) ≤ B * q.size := by
    have each (i : Fin t) :
        Assembly.work ((G.subgraph q.edges).treeCuts (states q i).1.property) K +
          Assembly.work ((G.subgraph q.edges).treeCuts (states q i).2.property) K ≤
        292 * L * q.size := by
      refine (Nat.add_le_add (Assembly.work_le _ _) (Assembly.work_le _ _)).trans_eq ?_
      rw [Fintype.card_coe, Query.size]
      unfold L
      ring
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans_eq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    unfold B
    ring
  have agg (qs : List (Query E Ω K)) :
      (qs.map fun q => q.assemblies G (states q)).sum ≤ B * (qs.map Query.size).sum := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (one q) ih
  exact (agg _).trans (Nat.mul_le_mul_left _ (Q.trace_size n S k a τ))

end GraphicMI.LGraph
