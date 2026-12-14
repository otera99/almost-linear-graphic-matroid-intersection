module

public import GraphicMI.Ram.CentroidGroups

/-!
# A layer constructed from compact component IDs

Use heads of buckets as seeds, in the order induced by the compact
input numbering. A single table of temporary IDs is shared by all
regions of each layer.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search Search.Indexed

variable {n m : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (P : TreeCuts G T) (s : Selector G T)

abbrev Layer (n m : ℕ) := Vector (Option (Row (Fin n) (Fin m))) n

def ByHead : Prop := ∀ U x, s.seed U x = (localList U).headD x

def AccurateAt (i : ℕ) (a : Layer n m) : Prop :=
  ∀ x : Fin n, Correct P ((s.hierarchy P).root i x) x (get some none a x)

variable {P s} {i : ℕ} {a : Layer n m} {key : Fin n → Fin n}
  {inc : Fin n → List (Fin n × Fin m)}

theorem Classes.order (h : Classes ((s.hierarchy P).block i) key) (hs : ByHead s)
    (x : Fin n) :
    let b := block key s.adj (key x)
    (discovery s.adj b).1 = (s.hierarchy P).root i x ∧
      Order G T ((s.hierarchy P).root i x) ((s.hierarchy P).block i x)
        (discovery s.adj b).2 := by
  obtain ⟨_,hi,hd,hf⟩ := h.details s.adj x
  exact s.discover P i x hi (hd.trans (hs _ _).symm) hf

theorem Classes.layer (h : Classes ((s.hierarchy P).block i) key)
    (hs : ByHead s) (hi : Labelled G T inc) :
    AccurateAt P s i (level some s.adj inc (blocks key s.adj)) := by
  intro x
  let H := s.hierarchy P
  let emitList := fun l : List (Fin n) =>
    level some s.adj inc (l.map (block key s.adj))
  have go (l : List (Fin n)) (hl : ∀ p ∈ l, key p = p) (hm : key x ∈ l) :
      Correct P (H.root i x) x (get some none (emitList l) x) := by
    induction l with
    | nil => contradiction
    | cons p l ih =>
      have hp := hl p (List.mem_cons_self ..)
      have ho := h.order hs p
      rw [hp] at ho
      have hh := fill_spec P some inc global hi ho.2 (Finset.subset_univ _) (emitList l)
      have he : emitList (p :: l) =
          fill some inc (emitList l) (H.root i p) (discovery s.adj (block key s.adj p)).2 := by
        simp only [emitList,List.map_cons,level,List.reverse_cons,List.foldl_append,
          List.foldl_cons,List.foldl_nil,Search.Indexed.emit,ho.1,H]
      rw [he]
      by_cases hx : x ∈ H.block i p
      · rw [H.root_eq _ _ _ hx]
        exact hh.1 x hx
      rw [hh.2 x hx]
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        ((List.mem_cons.mp hm).resolve_left (fun he => hx ((h.mem p x).mp (he.trans hp.symm))))
  rw [blocks_eq]
  exact go _ (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
    (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (h.fixed x)⟩)

namespace AccurateAt

theorem none_iff (h : AccurateAt P s i a) (x : Fin n) :
    get some none a x = none ↔ (s.hierarchy P).root i x = x := by
  have hh := h x
  cases hx : get some none a x with
  | none =>
    rw [hx] at hh
    exact iff_of_true rfl hh
  | some r =>
    rw [hx] at hh
    exact iff_of_false (by simp) (Ne.symm (show Present P _ _ r from hh).ne)

theorem branch (h : AccurateAt P s i a) (x : Fin n) :
    (get some none a x).map Row.branch = P.branch ((s.hierarchy P).root i x) x := by
  have hh := h x
  cases hx : get some none a x with
  | none =>
    rw [hx] at hh
    exact ((P.branch_none (s.root_joined P i x).symm).mpr hh).symm
  | some r =>
    rw [hx] at hh
    exact (show Present P _ _ r from hh).branch.symm

theorem child (h : AccurateAt P s i a) (x : Fin n) :
    Assembly.rowKey G some a x ∈ (s.hierarchy P).block (i+1) x := by
  let H := s.hierarchy P
  unfold Assembly.rowKey
  rw [h.branch]
  cases hb : P.branch ((s.hierarchy P).root i x) x with
  | none => exact H.mem_block _ _
  | some e =>
    have hc : P.Region (H.block i x) := H.block_good i x
    have hx := H.mem_block i x
    have hr := H.root_mem i x
    have hj := (s.root_joined P i x).symm
    obtain ⟨he,_⟩ := (P.branch_iff hj).mp hb
    have hs := hc.closed hr hx he (z := G.src e) (Or.inl rfl)
    have hd := hc.closed hr hx he (z := G.dst e) (Or.inr rfl)
    have hn : G.src e ≠ G.dst e := fun eq => P.separates _ (P.mem_path.mp he).1 (congrArg _ eq)
    have heq : get some none a (G.src e) = none ↔ (s.hierarchy P).root i x = G.src e := by
      rw [h.none_iff,H.root_eq _ _ _ hs]
    dsimp only
    rw [Hierarchy.mem_block_succ]
    split
    next h₁ =>
      have hne := mt heq.mpr (Option.isSome_iff_ne_none.mp h₁)
      exact ⟨hs,P.branch_vertex hj he (Or.inl rfl) hne⟩
    next h₀ =>
      have he' := heq.mp (by cases hh : get some none a (G.src e) <;> simp_all)
      exact ⟨hd,P.branch_vertex hj he (Or.inr rfl) (he' ▸ hn)⟩

theorem next (h : AccurateAt P s i a) :
    Classes ((s.hierarchy P).block (i+1)) (Assembly.rowKey G some a) := by
  let H := s.hierarchy P
  let k := Assembly.rowKey G some a
  have eq (x y : Fin n) (hm : y ∈ H.block (i+1) x) : k y = k x := by
    obtain ⟨hy,hb⟩ := (H.mem_block_succ _ _ _).mp hm
    have hr := H.root_eq _ _ _ hy
    unfold k Assembly.rowKey
    rw [h.branch,h.branch,hr]
    change P.branch (H.root i x) y = P.branch (H.root i x) x at hb
    rw [hb]
    cases he : P.branch (H.root i x) x with
    | some => rfl
    | none =>
      have hx := (P.branch_none (s.root_joined P i x).symm).mp he
      have hy' := (P.branch_none (s.root_joined P i y).symm).mp
        ((congrArg (fun v => P.branch v y) hr).trans (hb.trans he))
      exact hy'.symm.trans (hr.trans hx)
  refine ⟨fun x => eq _ _ (h.child x),fun x y => ⟨?_,eq _ _⟩⟩
  intro he
  have hy := h.child y
  rw [he] at hy
  rw [← H.block_eq _ x _ (h.child x),H.block_eq _ y _ hy]
  exact H.mem_block _ _

end AccurateAt
end GraphicMI.Ram.CentroidRoots
