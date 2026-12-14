module

public import GraphicMI.Ram.CentroidBuckets

/-!
# Shared scratch and output buffers of the region sweep

A single pair of visited vectors and a single pair of score vectors
serve all components. The discovery arrays reuse the same prefix.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Median Dfs

structure State (n m : ℕ) where
  a : Counts n
  v : Counts n
  u : Counts n
  s : Counts n
  z : Counts n
  xs : List ℕ
  ys : List ℕ
  zs : List ℕ
  rows : Layer n m

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (part : Fin n → Finset (Fin n))

def initial (n m : ℕ) : State n m where
  a := fun _ => 0
  v := fun _ => 0
  u := fun _ => 0
  s := fun _ => 1
  z := fun _ => offset n
  xs := List.replicate n 0
  ys := List.replicate n 0
  zs := List.replicate n 0
  rows := Vector.replicate n none

def numbers (i : ℕ) := (Schedule.vertices n i).filter fun x => decide (key x = x)

@[simp] theorem numbers_nil : numbers key 0 = [] := by
  simp [numbers,Schedule.vertices,List.drop_eq_nil_of_le]

@[simp] theorem numbers_all : numbers key n = reps key := by
  simp [numbers,Schedule.vertices,reps]

theorem numbers_step {i : ℕ} (hi : i < n) :
    let p : Fin n := ⟨n-1-i,by omega⟩
    numbers key (i+1) = if key p = p then p::numbers key i else numbers key i := by
  unfold numbers Schedule.vertices
  rw [List.drop_eq_getElem_cons (by simp; omega),List.getElem_finRange]
  rw [show n-(i+1)+1 = n-i by omega]
  simp [List.filter_cons,show n-(i+1) = n-1-i by omega]

def update (p : Fin n) (b : State n m) : State n m :=
  let U := part p
  let r := K.seed U p
  let h := Region.first D U r p key K.adj b.a
  let l := Region.second D U r p key K.adj b.a
  let s := Median.sizes b.s h.state.pairs
  ⟨l.stack,doneFlags b.v U,doneFlags b.u U,s,
   word b.z s (h.state.pairs.length+1) h.state.pairs,
   parent l.state.pairs ++ b.xs.drop (U.card-1),
   child l.state.pairs ++ b.ys.drop (U.card-1),
   Columns.labels inc l.state.pairs ++ b.zs.drop (U.card-1),
   Region.rows D U r p key K.adj inc b.a b.rows⟩

def after (i : ℕ) :=
  (numbers key i).foldr (update D K key inc part) (initial n m)

theorem after_step {i : ℕ} (hi : i < n) :
    let p : Fin n := ⟨n-1-i,by omega⟩
    let b := after D K key inc part i
    after D K key inc part (i+1) =
      if key p = p then update D K key inc part p b else b := by
  dsimp only
  unfold after
  rw [numbers_step key hi]
  split <;> rfl

structure Good (key : Fin n → Fin n) (i : ℕ) (b : State n m) : Prop where
  xs : b.xs.length = n
  ys : b.ys.length = n
  zs : b.zs.length = n
  sizes : ∀ x, b.s x ≤ n
  clear : ∀ x, (key x).val < n-i →
    b.v x = 0 ∧ b.u x = 0 ∧ b.s x = 1 ∧ b.z x = offset n

theorem good (P : TreeCuts G T) (j : ℕ) (h : Classes ((K.hierarchy P).block j) key)
    {i : ℕ} (hi : i ≤ n) : Good key i (after D K key inc ((K.hierarchy P).block j) i) := by
  induction i with
  | zero =>
    simp only [after,numbers_nil,List.foldr_nil]
    constructor
    · simp [initial]
    · simp [initial]
    · simp [initial]
    · exact fun x => Nat.pos_of_ne_zero (by have := x.isLt; omega)
    · simp [initial]
  | succ i ih =>
    have hlt := Nat.lt_of_succ_le hi
    specialize ih hlt.le
    let p : Fin n := ⟨n-1-i,by omega⟩
    let U := (K.hierarchy P).block j p
    let r := K.seed U p
    let b := after D K key inc ((K.hierarchy P).block j) i
    rw [after_step _ _ _ _ _ hlt]
    split
    next hp =>
      have he (x) : key x = p ↔ x ∈ U := by
        have hp' : key p = p := hp
        simpa only [hp'] using h.mem p x
      have old (x) (hx : x ∈ U) := ih.clear x
        (show (key x).val < n-i by rw [(he x).mpr hx]; change n-1-i < n-i; omega)
      let a := Region.first D U r p key K.adj b.a
      let l := Region.second D U r p key K.adj b.a
      have hu : U.Nonempty := (K.hierarchy P).block_nonempty j p
      have hc : P.Region U := (K.hierarchy P).block_good j p
      have ha : Order G T r U a.state.pairs := by
        unfold a Region.first
        rw [walk_state]
        exact Search.order _ _ K.incidence (by simp [region,he])
          (P.region_connected hc) (K.mem U hu p)
      have hl := Region.order D U p key b.a P K hu hc he
      have hlen : l.state.pairs.length = U.card-1 := by rw [← hl.length,Nat.add_sub_cancel]
      have hle : U.card ≤ n := U.card_le_univ.trans_eq (by simp)
      have hx : b.xs.length = n := ih.xs
      have hy : b.ys.length = n := ih.ys
      have hz : b.zs.length = n := ih.zs
      refine ⟨?_,?_,?_,region_bound ha b.s ih.sizes (fun x hx => (old x hx).2.2.1),?_⟩
      · change (parent l.state.pairs ++ b.xs.drop (U.card-1)).length = n
        rw [List.length_append,parent_length,hlen,List.length_drop,hx]
        omega
      · change (child l.state.pairs ++ b.ys.drop (U.card-1)).length = n
        rw [List.length_append,child_length,hlen,List.length_drop,hy]
        omega
      · change (Columns.labels inc l.state.pairs ++ b.zs.drop (U.card-1)).length = n
        rw [List.length_append,Columns.labels_len,hlen,List.length_drop,hz]
        omega
      · intro x hx
        have hn : x ∉ U := fun hu => by rw [(he x).mpr hu] at hx; change n-1-i < n-(i+1) at hx; omega
        have ho := ih.clear x (by omega)
        exact ⟨(ite_eq_right hn).trans ho.1,(ite_eq_right hn).trans ho.2.1,
          (inert ha b.s hn).trans ho.2.2.1,
          (word_inert ha b.z _ _ hn).trans ho.2.2.2⟩
    next =>
      exact ⟨ih.xs,ih.ys,ih.zs,ih.sizes,fun x hx => ih.clear x (by omega)⟩

theorem rows_eq (P : TreeCuts G T) (j : ℕ) (h : Classes ((K.hierarchy P).block j) key)
    (hs : ByHead K) :
    (after D K key inc ((K.hierarchy P).block j) n).rows =
      Indexed.level some K.adj inc (blocks key K.adj) := by
  rw [after,numbers_all,blocks_eq]
  have aux (l : List (Fin n)) (hl : ∀ p ∈ l, key p = p) :
      (l.foldr (update D K key inc ((K.hierarchy P).block j)) (initial n m)).rows =
        Indexed.level some K.adj inc (l.map (block key K.adj)) := by
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldr_cons,List.map_cons,Indexed.level,List.reverse_cons,List.foldl_append,
        List.foldl_cons,List.foldl_nil]
      dsimp only [update]
      rw [Region.matches_emit _ _ _ _ h hs p (hl _ (List.mem_cons_self ..)),
        ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))]
      rfl
  exact aux _ (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)

end GraphicMI.Ram.CentroidRoots.Sweep
