module

public import GraphicMI.Ram.CentroidStream
public import GraphicMI.Ram.CentroidScratch

/-! The successive RAM output columns match all cells of the matrix
enumerated by the compact layout. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Indexed Median Dfs EntryScan

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (inc : Columns.Inc n m) (P : TreeCuts G T)
  (z : Vector ℕ n) (N : ℕ) (i : ℕ)

def keys := (buildRows G z K.adj inc N i).key

def group := names (keys K inc z N i)

def layer := level some K.adj inc (blocks (keys K inc z N i) K.adj)

noncomputable def slots := scratch D K (keys K inc z N i) inc ((K.hierarchy P).block i)
def ex := Columns.exits (layer K inc z N i)
def pa := Columns.parents (layer K inc z N i) (n*i)
def br := Columns.branches (layer K inc z N i)

def matrix := (buildRows G z K.adj inc N (levels N)).rows

theorem group_len : (group K inc z N i).length = n := names_length _
theorem ex_len : (ex K inc z N i).length = n := Columns.exits_len _
theorem pa_len : (pa K inc z N i).length = n := Columns.parents_len _ _
theorem br_len : (br K inc z N i).length = n := Columns.branches_len _

@[simp] theorem group_zero : group K inc z N 0 = names (root z) := rfl

theorem group_next (hi : i < levels N) :
    group K inc z N (i+1) = names (Assembly.rowKey G some (layer K inc z N i)) := by
  rw [group,keys,buildRows,dite_eq_left hi]
  rfl

theorem layer_eq (j : Level N) : (matrix K inc z N)[j.val] = layer K inc z N j.val := by
  have go (l : ℕ) (hl : l ≤ levels N) (hj : j.val < l) :
      (buildRows G z K.adj inc N l).rows[j.val] = layer K inc z N j.val := by
    induction l with
    | zero => omega
    | succ l ih =>
      have hlt := Nat.lt_of_succ_le hl
      rw [buildRows,dite_eq_left hlt]
      dsimp only
      by_cases he : l = j.val
      · subst l
        rw [Vector.getElem_set_self]
        rfl
      rw [Vector.getElem_set_ne hlt j.isLt he]
      exact ih hlt.le (by omega)
  exact go _ le_rfl j.isLt

theorem flatten (f : ℕ → List ℕ) (g : Fin (cells n N) → ℕ)
    (hl : ∀ j, (f j).length = n)
    (he : ∀ (j : Level N) (x : Fin n), (f j.val)[x.val]'(by rw [hl]; exact x.isLt) = g (addr (j,x))) :
    chunk f (levels N) = List.ofFn g := by
  rw [List.ofFn_mul,chunk]
  congr 2
  funext j
  apply List.ext_getElem
  · simp [hl]
  intro x hx _
  have ht : x < n := by rwa [hl] at hx
  rw [List.getElem_ofFn,show (⟨j.val*n+x,_⟩ : Fin (cells n N)) = addr (j,⟨x,ht⟩) from
    Fin.ext (by rw [addr_val]; simp [Nat.add_comm,Nat.mul_comm])]
  exact he j ⟨x,ht⟩

theorem ex_eq : chunk (ex K inc z N) (levels N) = List.ofFn (Sparse.edge (matrix K inc z N)) := by
  apply flatten N _ _ (ex_len K inc z N)
  intro j x
  have h := Columns.ex_eq (matrix K inc z N) j x
  simpa only [layer_eq,ex] using h

theorem pa_eq : chunk (pa K inc z N) (levels N) = List.ofFn (Sparse.pa (matrix K inc z N)) := by
  apply flatten N _ _ (pa_len K inc z N)
  intro j x
  have h := Columns.pa_eq (matrix K inc z N) j x
  simpa only [layer_eq,pa] using h

theorem br_eq : chunk (br K inc z N) (levels N) = List.ofFn (Sparse.branch (matrix K inc z N)) := by
  apply flatten N _ _ (br_len K inc z N)
  intro j x
  have h := Columns.br_eq (matrix K inc z N) j x
  simpa only [layer_eq,br] using h

variable {S : ℕ → ℕ}

theorem classes (h : CentroidRoots.Valid G S) (hs : ByHead K)
    (hl : Indexed.Labelled G T inc) (hi : i < levels N) :
    Classes ((K.hierarchy P).block i) (keys K inc (table n S) N i) :=
  (h.prefix P (N := N) hs hl hi.le).classes

theorem slots_len (h : CentroidRoots.Valid G S) (hs : ByHead K)
    (hl : Indexed.Labelled G T inc) (hi : i < levels N) :
    (slots D K inc P (table n S) N i).length = 11*n :=
  scratch_len D K _ inc _ (good D K _ inc P i (classes K inc P N i h hs hl hi) le_rfl)

end GraphicMI.Ram.CentroidRoots.Sweep
