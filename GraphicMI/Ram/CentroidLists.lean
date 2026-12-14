module

public import GraphicMI.Ram.CentroidChain

/-!
# Compiling an ordered list of selected edges to the linked incidence format

Each selected edge contributes two directed incidences. Scanning them
in reverse leaves every incidence list in the prescribed forward order.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs.Lists

open LGraph TreeCuts Search Median

structure Dart (n m : ℕ) where
  src : Fin n
  dst : Fin n
  label : Fin m

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (es : List (Fin m))

def twin (e : Fin m) : List (Dart n m) :=
  [⟨G.dst e,G.src e,e⟩,⟨G.src e,G.dst e,e⟩]

def both := es.flatMap (twin G)

@[simp] theorem both_len : (both G es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [both,List.flatMap_cons,List.length_append,List.length_cons]
    rw [both] at ih
    rw [ih]
    simp [twin,Nat.mul_add,Nat.add_comm]

variable (xs : List (Dart n m))

def neighbors (x : Fin n) := (xs.filter (fun d => decide (d.src = x))).map Dart.dst

theorem adjacency : neighbors (both G es) = Search.build G es := by
  unfold Search.build
  rw [List.foldl_reverse]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons,← ih]
    funext x
    by_cases h : x = G.src e <;> by_cases h' : x = G.dst e <;>
      simp [neighbors,both,twin,Search.prepend,Function.update_apply,h,h',eq_comm] <;> grind

theorem mem {d : Dart n m} (h : d ∈ both G es) :
    d.label ∈ es ∧
      ((G.src d.label = d.src ∧ G.dst d.label = d.dst) ∨
       (G.src d.label = d.dst ∧ G.dst d.label = d.src)) := by
  obtain ⟨e,he,hd⟩ := List.mem_flatMap.mp h
  simp only [twin,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> simp [he]

theorem edge_eq {T : Finset (Fin m)} (P : TreeCuts G T)
    {inc : Columns.Inc n m} (hl : Indexed.Labelled G T inc) (he : ∀ e ∈ es, e ∈ T)
    {d : Dart n m} (h : d ∈ both G es) : Indexed.edgeTo inc d.dst d.src = some d.label := by
  obtain ⟨hm,ends⟩ := mem G es h
  have ht := he _ hm
  obtain ⟨e,he',hv,hends⟩ := Indexed.edgeTo_spec hl
    (show G.Adjacent T d.src d.dst from ⟨d.label,ht,ends⟩)
  suffices e = d.label by rw [hv,this]
  by_contra hn
  have hc := P.constant _ ht _ he' hn
  have hs := P.separates _ ht
  unfold Cross at hc hs
  grind

def point (l : List (Dart n m)) (x : Fin n) :=
  if l.any (fun d => decide (d.src = x)) then
    xs.length-l.length + l.findIdx (fun d => decide (d.src = x)) + 1
  else 0

theorem point_cons (d : Dart n m) (l : List (Dart n m)) (hl : l.length < xs.length) :
    point xs (d::l) = Function.update (point xs l) d.src (xs.length-l.length) := by
  funext x
  by_cases he : x = d.src
  · subst x
    simp [point,List.findIdx_cons]
    omega
  simp [point,List.findIdx_cons,Function.update_of_ne he,Ne.symm he]
  split <;> omega

def data : Darts n m xs.length where
  first := point xs xs
  src j := (xs.get j).src
  dst j := (xs.get j).dst
  label j := (xs.get j).label.val+1
  next j := point xs (xs.drop (j.val+1)) (xs.get j).src

theorem read (i : ℕ) (hi : i ≤ xs.length) (x : Fin n) :
    Neighbors (data xs) x (point xs (xs.drop i) x) (neighbors (xs.drop i) x) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [point,neighbors]; exact .nil
  | of_succ i hi ih =>
    let j := (⟨i,hi⟩ : Fin xs.length)
    rw [List.drop_eq_getElem_cons hi,point_cons _ _ _ (by rw [List.length_drop]; omega),
      List.length_drop,show xs.length - (xs.length - (i+1)) = i+1 by omega]
    by_cases he : x = xs[i].src
    · subst x
      rw [Function.update_self]
      change Neighbors _ _ (j.val+1) _
      simp only [neighbors,List.filter_cons,decide_true,↓reduceIte,List.map_cons]
      exact Neighbors.cons j rfl ih
    rw [Function.update_of_ne he]
    simpa only [neighbors,List.filter_cons,Ne.symm he,decide_false,Bool.false_eq_true,↓reduceIte] using ih

theorem valid {T : Finset (Fin m)} (P : TreeCuts G T)
    {inc : Columns.Inc n m} (hl : Indexed.Labelled G T inc) (he : ∀ e ∈ es, e ∈ T) :
    Represents (data (both G es)) (Search.build G es) inc := by
  constructor
  · intro x
    rw [← adjacency]
    exact read _ 0 (Nat.zero_le _) x
  · intro j
    change _ = branchId m (Indexed.edgeTo inc ((both G es).get j).dst ((both G es).get j).src)
    rw [edge_eq G es P hl he (List.get_mem ..)]
    rfl

end GraphicMI.Ram.CentroidRoots.Dfs.Lists
