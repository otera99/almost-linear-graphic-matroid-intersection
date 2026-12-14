module

public import GraphicMI.Graph
public import Mathlib.Data.Fintype.Sets

/-!
# Removing loops before the graphic intersection algorithm

A deleted edge is a loop on at least one side. No common forest can
contain it. Parallel labels, and all vertices including isolated ones,
are retained.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V W E D : Type*} (G : LGraph V E) (H : LGraph W E)

def Loopless : Prop := ∀ e, G.src e ≠ G.dst e

/-- Restrict labels along any embedding, leaving all vertices unchanged. -/
def restrict (f : D ↪ E) : LGraph V D := ⟨G.src ∘ f, G.dst ∘ f⟩

theorem forest_restrict (f : D ↪ E) (S : Finset D) :
    (G.restrict f).Forest S ↔ G.Forest (S.map f) := by
  constructor
  · intro hs e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨c, hc, hu⟩ := hs i hi
    refine ⟨c, hc, ?_⟩
    intro e' he' hne
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he'
    exact hu j hj (fun h => hne (congrArg f h))
  · intro hs i hi
    obtain ⟨c, hc, hu⟩ := hs (f i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    exact ⟨c, hc, fun j hj hne =>
      hu (f j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (f.injective.ne hne)⟩

theorem Forest.no_loop {G : LGraph V E} {S : Finset E} (hs : G.Forest S)
    {e : E} (he : e ∈ S) : G.src e ≠ G.dst e := by
  obtain ⟨c, hc, _⟩ := hs e he
  exact fun h => hc (congrArg c h)

/-- An edge label survives exactly when both representations are nonloops. -/
def Active (e : E) : Prop := G.src e ≠ G.dst e ∧ H.src e ≠ H.dst e

instance [DecidableEq V] [DecidableEq W] : DecidablePred (G.Active H) :=
  fun _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≠ _))

abbrev Live := {e // G.Active H e}

def embed : G.Live H ↪ E := Function.Embedding.subtype (G.Active H)

theorem left_loopless : (G.restrict (G.embed H)).Loopless := fun e => e.property.1

theorem right_loopless : (H.restrict (G.embed H)).Loopless := fun e => e.property.2

theorem live_card [Fintype E] [DecidablePred (G.Active H)] :
    Fintype.card (G.Live H) ≤ Fintype.card E :=
  Fintype.card_le_of_injective _ (G.embed H).injective

/-- Every common forest is recovered without loss from the reduced label set. -/
theorem common_forest_lift {S : Finset E} (hs : G.Forest S) (ht : H.Forest S) :
    ∃ J : Finset (G.Live H), J.map (G.embed H) = S := by
  classical
  exact ⟨S.subtype (G.Active H), Finset.subtype_map_of_mem
    (fun _ he => ⟨hs.no_loop he, ht.no_loop he⟩)⟩

end GraphicMI.LGraph
