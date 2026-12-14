module

public import GraphicMI.CentroidLookup
public import GraphicMI.DecodeExchange

/-!
# Input connectors and class labels from indexed branch tables

The first level with different branch labels is the unique splitting
level of a graph edge. Earlier levels have both endpoints in the same
child. Later levels need not be inspected. This argument permits
repeated labels in disjoint regions and at different depths.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {T : Finset E} {m n N : ℕ}
  (slot : V → Option (Fin m)) (z : Rows V E m N)
  (G : LGraph V E) [DecidableEq E]

def splitLevel (e : E) : Level N :=
  ((List.finRange (1 + Nat.clog 2 (2 * N))).find? (fun i =>
    decide (sideAt slot z i (G.src e) ≠ sideAt slot z i (G.dst e)))).getD ⟨0, by omega⟩

structure Input (V : Type*) (N : ℕ) where
  layer : Level N
  left : Option (Level N × V)
  right : Option (Level N × V)
  leftId : ℕ
  rightId : ℕ

def Input.entry (p : Input V N) (b : Bool) := if b then p.right else p.left

def Input.side (p : Input V N) (b : Bool) := if b then p.rightId else p.leftId

def Input.classIndex (p : Input V N) (b : Bool) : ℕ :=
  2 * p.layer.val + if p.side b < p.side (!b) then 0 else 1

def makeInput (number : Option E → ℕ) (e : E) : Input V N :=
  let i := splitLevel slot z G e
  ⟨i, gateAt slot z i (G.src e), gateAt slot z i (G.dst e),
    number (sideAt slot z i (G.src e)), number (sideAt slot z i (G.dst e))⟩

def inputs (idx : E ≃ Fin n) (number : Option E → ℕ) : Vector (Input V N) n :=
  Vector.ofFn fun j => makeInput slot z G number (idx.symm j)

def getInput (t : Vector (Input V N) n) (j : Fin n) := t[j.val]

variable {slot z G} [Fintype V] (P : TreeCuts G T) (A : P.Placement N)

theorem Accurate.split (h : Accurate slot z P) (e : E) :
    splitLevel slot z G e = A.layer e := by
  let test (i : Level N) := decide (sideAt slot z i (G.src e) ≠ sideAt slot z i (G.dst e))
  have hdiff : test (A.layer e) = true := by
    apply decide_eq_true
    rw [h.side, h.side, P.hierarchy.root_eq _ _ _ (A.inside e)]
    exact A.split e
  have hsame (i : Level N) (hi : i.val < (A.layer e).val) : test i = false := by
    obtain ⟨hm, hb⟩ := (P.hierarchy.mem_block_succ i _ _).mp
      (P.hierarchy.block_subset hi _ (A.inside e))
    have eq : sideAt slot z i (G.src e) = sideAt slot z i (G.dst e) := by
      rw [h.side, h.side, P.hierarchy.root_eq _ _ _ hm]
      exact hb.symm
    exact decide_eq_false (not_not.mpr eq)
  have heq : (List.finRange (1 + Nat.clog 2 (2 * N))).find? test = some (A.layer e) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨hdiff, (A.layer e).val, by simp, by simp, ?_⟩
    intro j hj
    rw [hsame _ (by simp [hj])]
    rfl
  unfold splitLevel
  rw [heq]
  rfl

variable [DecidableEq V]

theorem Accurate.entry (h : Accurate slot z P) (num : Option E → ℕ) (e : E) (b : Bool) :
    (makeInput slot z G num e).entry b = (A.gates.entry e b).map Subtype.val := by
  cases b <;> simp only [makeInput, h.split P A, Input.entry, Bool.false_eq_true, ↓reduceIte] <;>
    exact h.gate _ _

variable [Fintype E]

theorem Accurate.branch (h : Accurate slot z P) (e : E) (b : Bool) :
    (makeInput slot z G (Placement.number E) e).side b = A.layout.side e b := by
  change _ = Placement.number E (P.branch (A.center e) (Gates.endpoint G e b))
  rw [← A.center_eq e b, ← h.side]
  cases b <;> simp [Input.side, makeInput, h.split P A, Gates.endpoint]

theorem Accurate.classIndex (h : Accurate slot z P)
    (f : Gates.Arc E ↥T (P.Site N) → ℕ) (e : E) :
    (makeInput slot z G (Placement.number E) e).classIndex (Gates.firstSide f e) =
      (A.layout.rowTag f e).val := by
  rw [Input.classIndex, h.branch P A, h.branch P A]
  simp only [makeInput, h.split P A]
  rfl

/-- All input connectors and class indices result from one vector build
given an edge numbering and branch identifiers. -/
theorem Accurate.inputs (h : Accurate slot z P) (idx : E ≃ Fin n)
    (f : Gates.Arc E ↥T (P.Site N) → ℕ) (e : E) :
    let u := getInput (inputs slot z G idx (Placement.number E)) (idx e)
    (∀ b, u.entry b = (A.gates.entry e b).map Subtype.val) ∧
    (∀ b, u.side b = A.layout.side e b) ∧
    u.classIndex (Gates.firstSide f e) = (A.layout.rowTag f e).val := by
  simp only [getInput, Indexed.inputs, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  exact ⟨h.entry P A (Placement.number E) e, h.branch P A e, h.classIndex P A f e⟩

end GraphicMI.LGraph.TreeCuts.Search.Indexed
