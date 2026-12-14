module

public import GraphicMI.Ram.CentroidAssembly
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Scan counts for the compact hierarchy

The counted execution now includes all initial and subsequent grouping
passes. The representative column is read directly, and selecting the
first element of a bucket requires no further search.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search Search.Indexed

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {P : TreeCuts G T} {s : Selector G T} {i : ℕ}
  {part : Fin n → Finset (Fin n)} {key : Fin n → Fin n}
  {inc : Fin n → List (Fin n × Fin m)}

theorem Classes.disjoint (h : Classes part key) :
    Set.PairwiseDisjoint (reps key).toFinset part := by
  have fixed (x) (hx : x ∈ (reps key).toFinset) : key x = x :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  intro x hx y hy hne
  apply Finset.disjoint_left.mpr
  intro z hx' hy'
  have he := ((h.mem x z).mpr hx').symm.trans ((h.mem y z).mpr hy')
  exact hne ((fixed x hx).symm.trans (he.trans (fixed y hy)))

theorem Classes.all (h : Classes part key) :
    (reps key).toFinset.biUnion part = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  refine Finset.mem_biUnion.mpr ⟨key x,?_,(h.mem _ _).mp (h.fixed x).symm⟩
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true (h.fixed x)⟩)

theorem Classes.block_le (h : Classes ((s.hierarchy P).block i) key) (hs : ByHead s)
    (he : ∀ x, (inc x).map Prod.fst = s.adj x) (x : Fin n) :
    let U := (s.hierarchy P).block i x
    blockWork inc s.adj (block key s.adj (key x)) ≤ 12 * U.card + 8 * budget s.adj U := by
  let U := (s.hierarchy P).block i x
  let b := block key s.adj (key x)
  obtain ⟨hc,hi,hd,hf⟩ := h.details s.adj x
  have hp (z : Fin n) (hz : z ∈ U) : pairScans s.adj b z ≤ budget s.adj U := by
    have hw := pushed_bound s.adj _ s.incidence hi.mem b.fuel (start_valid s.adj hz s.incidence)
    have hh : budget s.adj {z} = (s.adj z).length := by simp [budget]
    rw [hh,Nat.add_comm] at hw
    exact hw
  have hz : b.seed ∈ U := by
    rw [show b.seed = _ from hd,← hs]
    exact s.mem U ((s.hierarchy P).block_nonempty i x) x
  obtain ⟨hr,ho⟩ := h.order hs x
  have h₁ := hp b.seed hz
  have h₂ := hp ((s.hierarchy P).root i x) ((s.hierarchy P).root_mem i x)
  have hl := labelScans_bound inc _ he ho
  dsimp only [blockWork]
  rw [hc,hf,hr]
  unfold b U at *
  omega

theorem Classes.sum_le (h : Classes ((s.hierarchy P).block i) key) (hs : ByHead s)
    (he : ∀ x, (inc x).map Prod.fst = s.adj x) :
    Assembly.blockSum inc s.adj (blocks key s.adj) ≤ 12*n + 8*budget s.adj Finset.univ := by
  let U := (s.hierarchy P).block i
  let R := (reps key).toFinset
  have hc : (∑ p ∈ R, (U p).card) = n := by
    rw [← Finset.card_biUnion h.disjoint,h.all,Finset.card_univ,Fintype.card_fin]
  have hb : (∑ p ∈ R, budget s.adj (U p)) = budget s.adj Finset.univ := by
    have hsum : budget s.adj (R.biUnion U) = ∑ p ∈ R, budget s.adj (U p) :=
      Finset.sum_biUnion h.disjoint
    rw [← hsum,h.all]
  have hn : (reps key).Nodup := (List.nodup_finRange _).filter _
  rw [Assembly.blockSum,blocks_eq,List.map_map,← List.sum_toFinset _ hn]
  calc
    _ ≤ ∑ p ∈ R, (12 * (U p).card + 8 * budget s.adj (U p)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : key p = p := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      have hx := h.block_le hs he p
      rw [hp'] at hx
      exact hx
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hc,hb]

variable (G) (z : Vector ℕ n) (f : Vector ℕ m)

/-- Per layer the 15 scans allow reading all compact vertices, building the
two bucket buffers, reversing and filtering the representative list,
computing lengths, and initializing the gate row. The incidence lengths
themselves are included in `blockWork`. -/
def scansAt (N i : ℕ) :=
  let es := treeLabels f
  let a := get some [] (adjacency some G es)
  let l := get some [] (labelled some G es)
  let k := (buildRows G z a l N i).key
  15*n + Assembly.blockSum l a (blocks k a)

/-- One scan of the forest flags, two adjacency tables, the layer
passes, and the comparison of the two branches at each input. -/
def scans (N : ℕ) :=
  let L := 1 + Nat.clog 2 (2*N)
  20*m + 4*L + (∑ i ∈ Finset.range L, scansAt G z f N i) + (2*L+8)*m

variable {G z f} {S : ℕ → ℕ}

theorem Valid.scansAt_le (h : Valid G S) (P : TreeCuts G T) (hf : Lists f T)
    (hn : n ≤ 2*m) (hi : i < 1 + Nat.clog 2 (2*N)) :
    scansAt G (table n S) f N i ≤ 70*m := by
  let s := chooseOrder G hf
  let l := get some [] (labelled some G (treeLabels f))
  have he : ∀ x, (l x).map Prod.fst = s.adj x :=
    labelled_neighbors some global _ (by simp)
  have hs : ByHead s := fun _ _ => rfl
  have hv := h.prefix P hs (labelled_ok hf G) (Nat.le_of_lt hi)
  have hb := hv.classes.sum_le hs he
  have hs' : budget s.adj Finset.univ ≤ 2*m :=
    (build_budget G (treeLabels f)).trans_le (Nat.mul_le_mul_left 2 (treeLabels_length f))
  dsimp only [scansAt]
  rw [neighbors]
  change 15*n + Assembly.blockSum l s.adj
    (blocks (buildRows G (table n S) s.adj l N i).key s.adj) ≤ 70*m
  unfold l at *
  omega

theorem Valid.scans_le (h : Valid G S) (P : TreeCuts G T) (hf : Lists f T)
    (hn : n ≤ 2*m) (N : ℕ) :
    scans G (table n S) f N ≤ 100 * (1 + Nat.clog 2 (2*N)) * (m+1) := by
  let L := 1 + Nat.clog 2 (2*N)
  have ht : (∑ i ∈ Finset.range L, scansAt G (table n S) f N i) ≤ L*(70*m) := by
    simpa using Finset.sum_le_sum (s := Finset.range L)
      (fun i hi => h.scansAt_le P hf hn (Finset.mem_range.mp hi))
  have hm : m ≤ L*m := Nat.le_mul_of_pos_left m (by unfold L; omega)
  change 20*m + 4*L + (∑ i ∈ Finset.range L, scansAt G (table n S) f N i) +
    (2*L+8)*m ≤ 100*L*(m+1)
  rw [Nat.mul_succ,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  rw [Nat.mul_left_comm] at ht
  omega

end GraphicMI.Ram.CentroidRoots
