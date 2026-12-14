module

public import GraphicMI.Ram.CentroidSparse
public import GraphicMI.Ram.CentroidMedian

/-!
# Three columns for one layer

Parent addresses are absolute offsets in the full hierarchy. An empty
row points to itself, matching the encoding used by `Wire`.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Columns

open LGraph TreeCuts Search.Indexed Median

abbrev Inc (n m : ℕ) := Fin n → List (Fin n × Fin m)
abbrev Record (n m : ℕ) := Option (Row (Fin n) (Fin m))

variable {n m N : ℕ} (t : Layer n m) (d : ℕ) (inc : Inc n m) (es : Pairs n)

def exCode (_ : Fin n) (r : Record n m) := branchId m (r.map Row.label)
def paCode (d : ℕ) (x : Fin n) (r : Record n m) := ((r.map Row.parent).getD x).val + d
def brCode (_ : Fin n) (r : Record n m) := branchId m (r.map Row.branch)

def col (code : Fin n → Record n m → ℕ) := List.ofFn fun x => code x (get some none t x)

def exits := col t exCode
def parents := col t (paCode d)
def branches := col t brCode

def labels := es.map (fun e => branchId m (edgeTo inc e.2 e.1))

@[simp] theorem exits_len : (exits t).length = n := List.length_ofFn
@[simp] theorem parents_len : (parents t d).length = n := List.length_ofFn
@[simp] theorem branches_len : (branches t).length = n := List.length_ofFn
@[simp] theorem labels_len : (labels inc es).length = es.length := List.length_map _

theorem ex_eq (z : Matrix n m N) (i : Level N) (x : Fin n) :
    (exits z[i.val])[x.val] = Sparse.edge z (addr (i,x)) := by
  simp [exits,col,exCode,Sparse.edge,exitAt,Search.Indexed.read]

theorem pa_eq (z : Matrix n m N) (i : Level N) (x : Fin n) :
    (parents z[i.val] (n*i.val))[x.val] = Sparse.pa z (addr (i,x)) := by
  simp only [parents,col,paCode,Sparse.pa,Equiv.symm_apply_apply,Search.Indexed.read,List.getElem_ofFn,Fin.eta]
  cases get some none z[i.val] x <;> exact (addr_val _ _).symm

theorem br_eq (z : Matrix n m N) (i : Level N) (x : Fin n) :
    (branches z[i.val])[x.val] = Sparse.branch z (addr (i,x)) := by
  simp [branches,col,brCode,Sparse.branch,sideAt,Search.Indexed.read]

theorem set_col (code : Fin n → Record n m → ℕ) (x : Fin n) (r : Record n m) :
    (col t code).set x.val (code x r) = col (put some t x r) code := by
  unfold col
  rw [set_word,get_put some global none t (Finset.mem_univ x)]
  congr 1
  funext v
  by_cases h : v = x
  · subst v
    simp
  · simp [Function.update_of_ne h]

theorem br_at (x : Fin n) : (branches t)[x.val] = brCode x (get some none t x) := by
  simp [branches,col]

theorem inherited (L : Record n m) (x y : Fin n) (e : Fin m) :
    brCode y (some (inheritRow x e L)) =
      if brCode x L = 0 then e.val + 1 else brCode x L := by
  cases L <;> simp [brCode,branchId,optIndex,inheritRow]

theorem attach {x y : Fin n} {e : Fin m} (he : edgeTo inc y x = some e) :
    assign some inc t (x,y) = put some t y (some (inheritRow x e (get some none t x))) := by
  simp [assign,he]

theorem fill_cons (r x y : Fin n) :
    fill some inc t r ((x,y) :: es) = assign some inc (fill some inc t r es) (x,y) := by
  rw [fill,List.reverse_cons,List.foldl_append]
  rfl

theorem write (x y : Fin n) (e : Fin m) (he : edgeTo inc y x = some e) :
    let u := assign some inc t (x,y)
    (exits t).set y.val (e.val+1) = exits u ∧
    (parents t d).set y.val (x.val+d) = parents u d ∧
    (branches t).set y.val (if (branches t)[x.val] = 0 then e.val+1 else (branches t)[x.val]) =
      branches u := by
  dsimp only
  rw [attach t inc he]
  let u := some (inheritRow x e (get some none t x))
  refine ⟨set_col t exCode y u,set_col t (paCode d) y u,?_⟩
  rw [br_at,← inherited _ _ y]
  exact set_col t brCode y _

@[simp] theorem clear_ex (r : Fin n) :
    (exits t).set r.val 0 = exits (put some t r none) := set_col t exCode r none

@[simp] theorem clear_pa (r : Fin n) :
    (parents t d).set r.val (r.val+d) = parents (put some t r none) d :=
  set_col t (paCode d) r none

@[simp] theorem clear_br (r : Fin n) :
    (branches t).set r.val 0 = branches (put some t r none) := set_col t brCode r none

@[simp] theorem fill_nil (r : Fin n) : fill some inc t r [] = put some t r none := rfl

theorem link {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)} {U : Finset (Fin n)}
    {r : Fin n} (h : Order G T r U es) (hc : Labelled G T inc)
    (p : Fin n × Fin n) (hp : p ∈ es) :
    ∃ e, edgeTo inc p.2 p.1 = some e := by
  induction h with
  | initial => contradiction
  | attach _ _ _ hxy ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨e,_,he,_⟩ := edgeTo_spec hc hxy
      exact ⟨e,he⟩
    exact ih hp

end GraphicMI.Ram.CentroidRoots.Columns
