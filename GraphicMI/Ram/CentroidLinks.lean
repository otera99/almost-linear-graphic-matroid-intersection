module

public import GraphicMI.Ram.CentroidCost
public import GraphicMI.CentroidTrial

/-!
# Recovering the exact flexible layout from the compact arrays

The layout metadata needed by the optimizer are sparse gate positions,
output labels, parent positions, entries, and two class choices per
input. In particular there is no lookup in a set of paths.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search.Indexed

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {P : TreeCuts G T} {S : ℕ → ℕ} {f : Vector ℕ m}

abbrev Matrix (n m N : ℕ) := Rows (Fin n) (Fin m) n N

def Matches (A : P.Arrangement N) (z : Matrix n m N) :=
  ∀ i : Level N, AccurateAt P A.selector i.val z[i.val]

namespace Matches

variable {A : P.Arrangement N} {z : Matrix n m N} (h : Matches A z)

include h

theorem gate (i : Level N) (x : Fin n) :
    gateAt some z i x = (A.locate i x).map Subtype.val := by
  have hv : Correct P (A.H.root i x) x (read some z i x) := h i x
  unfold gateAt
  cases hr : read some z i x with
  | none =>
    rw [hr] at hv
    have hx : A.H.root i x = x := hv
    rw [(A.none_iff i x).mpr hx.symm]
    rfl
  | some t =>
    rw [hr] at hv
    have hn := (show Present P _ _ t from hv).ne
    simp [Arrangement.locate,hn]

theorem row (g : A.Gate) :
    ∃ t, read some z g.val.1 g.val.2 = some t ∧ t.parent = g.hop.parent ∧
      t.label = g.hop.edge.val ∧ t.depth = P.dist g.val.2 g.root := by
  have hv : Correct P g.root g.val.2 (read some z g.val.1 g.val.2) := h g.val.1 g.val.2
  cases hr : read some z g.val.1 g.val.2 with
  | none =>
    rw [hr] at hv
    exact (g.property (show g.root = g.val.2 from hv).symm).elim
  | some t =>
    rw [hr] at hv
    change Present P g.root g.val.2 t at hv
    have he : t.label = g.hop.edge.val :=
      P.first_unique (A.selector.root_joined P g.val.1 g.val.2)
        hv.edge (hv.ends.imp And.left And.left) g.hop.on_path g.hop.child_incident
    have hp : t.parent = g.hop.parent := by
      have h₁ := hv.ends
      rw [he] at h₁
      have h₂ := g.hop.ends
      grind
    exact ⟨t,rfl,hp,he,hv.depth⟩

theorem up (g : A.Gate) :
    parentAt some z g.val = (A.gates.up g).map Subtype.val := by
  obtain ⟨t,hr,hp,_⟩ := h.row g
  unfold parentAt
  rw [hr]
  simp only [Option.bind_some,hp]
  exact h.gate _ _

theorem exit (g : A.Gate) : exitAt some z g.val = some (A.gates.exit g).val := by
  obtain ⟨t,hr,_,he,_⟩ := h.row g
  simp only [exitAt,hr,Option.map_some,he]
  rfl

theorem depth (g : A.Gate) : depthAt some z g.val = A.realization.depth g := by
  obtain ⟨t,hr,_,_,hd⟩ := h.row g
  simp only [depthAt,hr,Option.map_some,Option.getD_some,hd]
  rfl

theorem side (i : Level N) (x : Fin n) :
    sideAt some z i x = P.branch (A.H.root i x) x := (h i).branch x

theorem split (e : Fin m) : splitLevel some z G e = A.layer e := by
  let test (i : Level N) := decide (sideAt some z i (G.src e) ≠ sideAt some z i (G.dst e))
  have hdiff : test (A.layer e) = true := by
    apply decide_eq_true
    rw [h.side,h.side,A.H.root_eq _ _ _ (A.inside e)]
    exact A.split e
  have hsame (i : Level N) (hi : i.val < (A.layer e).val) : test i = false := by
    obtain ⟨hm,hb⟩ := (A.H.mem_block_succ i _ _).mp (A.H.block_subset hi _ (A.inside e))
    have eq : sideAt some z i (G.src e) = sideAt some z i (G.dst e) := by
      rw [h.side,h.side,A.H.root_eq _ _ _ hm]
      exact hb.symm
    exact decide_eq_false (not_not.mpr eq)
  have heq : (List.finRange _).find? test = some (A.layer e) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨hdiff,(A.layer e).val,by simp,by simp,?_⟩
    intro j hj
    rw [hsame _ (by simp [hj])]
    rfl
  unfold splitLevel
  rw [heq]
  rfl

variable (num : Option (Fin m) ↪ ℕ)

theorem entry (e : Fin m) (b : Bool) :
    (makeInput some z G num e).entry b = (A.gates.entry e b).map Subtype.val := by
  cases b <;> simp only [makeInput,h.split,Input.entry,Bool.false_eq_true,↓reduceIte] <;>
    exact h.gate _ _

theorem branch_id (e : Fin m) (b : Bool) :
    (makeInput some z G num e).side b = (A.layout num).side e b := by
  change _ = num (P.branch (A.center e) (Gates.endpoint G e b))
  rw [← A.root_eq e b,← h.side]
  cases b <;> simp [Input.side,makeInput,h.split,Gates.endpoint]

theorem tag (g : Gates.Arc (Fin m) ↥T A.Gate → ℕ) (e : Fin m) :
    (makeInput some z G num e).classIndex (Gates.firstSide g e) =
      ((A.layout num).rowTag g e).val := by
  rw [Input.classIndex,h.branch_id,h.branch_id]
  simp only [makeInput,h.split]
  rfl

end Matches

/-- The two compact output columns suffice to build the starting layout.
The same proof applies with just the mask replaced at later rounds. -/
theorem Valid.matches (h : Valid G S) (P : TreeCuts G T) (hf : Lists f T)
    (hl : G.Loopless) (hn : T.card ≤ N) :
    Matches ((chooseOrder G hf).arrange P hl hn) (CentroidRoots.assemble G (table n S) f N) :=
  fun i => h.assemble P hf i

theorem Valid.scene (h : Valid G S) (ht : G.SpanningForest T) (hf : Lists f T)
    (hl : G.Loopless) (hn : Fintype.card (Fin m) ≤ N) (num : Option (Fin m) ↪ ℕ) :
    let L := Scene.ofSelector hl hn ht (chooseOrder G hf) num
    let z := CentroidRoots.assemble G (table n S) f N
    (∀ g : L.shape.Gate, parentAt some z g.val = (L.shape.gates.up g).map Subtype.val ∧
      exitAt some z g.val = some (L.shape.gates.exit g).val) ∧
    (∀ e b, (makeInput some z G num e).entry b =
      (L.shape.gates.entry e b).map Subtype.val) ∧
    ∀ g : L.Arc → ℕ, ∀ e, (makeInput some z G num e).classIndex (Gates.firstSide g e) =
      (L.tag g e).val := by
  have hm := h.matches (G.treeCuts ht) hf hl (T.card_le_univ.trans hn)
  exact ⟨fun g => ⟨hm.up g,hm.exit g⟩,hm.entry num,hm.tag num⟩

end GraphicMI.Ram.CentroidRoots
