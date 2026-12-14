module

public import GraphicMI.Ram.CentroidPrepare

/-! Compute region sizes, incidence budgets, and seeds in one reverse
scan of the compact vertices. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Schedule

open LGraph TreeCuts Search.Indexed Median EntryScan WordRAM WordRAM.Sep WordRAM.Std

variable {n : ℕ} (key : Fin n → Fin n) (adj : Fin n → List (Fin n))
  (i : ℕ)

def vertices (n i : ℕ) := (List.finRange n).drop (n-i)

def bag := Grouping.bag some (Grouping.run some key (vertices n i))

def degree (x : Fin n) := (adj x).length
def size (p : Fin n) := (bag key i p).1
def volume (p : Fin n) := ((bag key i p).2.map (degree adj)).sum
def start (p : Fin n) := ((bag key i p).2.head?.map Fin.val).getD 0

@[simp] theorem size_nil : List.ofFn (size key 0) = List.replicate n 0 := by
  unfold size bag Grouping.bag
  simp [Grouping.run,vertices,List.drop_eq_nil_of_le,get_replicate,List.ofFn_const]

@[simp] theorem vol_nil : List.ofFn (volume key adj 0) = List.replicate n 0 := by
  unfold volume bag Grouping.bag
  simp [Grouping.run,vertices,List.drop_eq_nil_of_le,get_replicate,List.ofFn_const]

@[simp] theorem start_nil : List.ofFn (start key 0) = List.replicate n 0 := by
  unfold start bag Grouping.bag
  simp [Grouping.run,vertices,List.drop_eq_nil_of_le,get_replicate,List.ofFn_const]

theorem full : bag key n = bucket key := by simp [bag,bucket,groups,vertices]

theorem facts {part : Fin n → Finset (Fin n)} (h : Classes part key) (p : Fin n) (hp : key p = p) :
    size key n p = (part p).card ∧ volume key adj n p = Search.budget adj (part p) ∧
    start key n p = ((localList (part p)).headD p).val := by
  obtain ⟨hc,_,_,hd⟩ := h.details adj p
  rw [hp] at hc hd
  simp only [size,volume,start,full]
  refine ⟨hc,hd,?_⟩
  have ht := h.list p
  rw [hp] at ht
  rw [ht]
  have hx := (local_mem (part p) p).mpr ((h.mem p p).mp rfl)
  cases he : localList (part p) with
  | nil => exact (List.not_mem_nil (he ▸ hx)).elim
  | cons => rfl

theorem bag_step (hi : i < n) :
    let x : Fin n := ⟨n-1-i,by omega⟩
    bag key (i+1) =
      Function.update (bag key i) (key x) ((bag key i (key x)).1+1,x::(bag key i (key x)).2) := by
  let x : Fin n := ⟨n-1-i,by omega⟩
  have hv : vertices n (i+1) = x::vertices n i := by
    rw [vertices,List.drop_eq_getElem_cons (by simp; omega),vertices]
    congr 1
    · apply Fin.ext
      simp [x]
      omega
    rw [show n-(i+1)+1 = n-i by omega]
  have hr : Grouping.run some key (vertices n (i+1)) =
      Grouping.add some key (Grouping.run some key (vertices n i)) x := by simp [hv,Grouping.run]
  unfold bag Grouping.bag
  rw [hr,Grouping.add]
  exact get_put some global _ _ (Finset.mem_univ _) _

theorem step (hi : i < n) :
    let x : Fin n := ⟨n-1-i,by omega⟩
    let p := key x
    size key (i+1) = Function.update (size key i) p (size key i p + 1) ∧
    volume key adj (i+1) =
      Function.update (volume key adj i) p (degree adj x + volume key adj i p) ∧
    start key (i+1) = Function.update (start key i) p x.val := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> funext y <;>
    simp only [size,volume,start,bag_step key i hi,Function.update_apply] <;> split <;> simp

theorem bound (p : Fin n) :
    size key i p ≤ n ∧ volume key adj i p ≤ Search.budget adj Finset.univ := by
  have hv := Grouping.run_valid some key global (by simp) (vertices n i)
    ((List.nodup_finRange n).drop) (by simp)
  have hd : (bag key i p).2.Nodup := hv.nodup _
  constructor
  · rw [size,show (bag key i p).1 = _ from hv.size p]
    exact (List.toFinset_card_of_nodup hd).symm.trans_le
      (Finset.card_le_univ _ |>.trans_eq (by simp))
  rw [volume,← List.sum_toFinset _ hd]
  exact Search.budget_mono _ (Finset.subset_univ _)

end GraphicMI.Ram.CentroidRoots.Schedule
