module

public import GraphicMI.Ram.Records

/-!
# Numbering the distinct endpoint names

Each of the two endpoint arrays occupies a contiguous set of m slots.
The name of a vertex need only distinguish it from other incident
vertices. Isolated vertices cost no slots and need no names.
-/

@[expose] public section

namespace GraphicMI.Ram.Compact

variable {l : ℕ} (key : Fin l → ℕ)

def names := Finset.univ.image key

theorem mem_names (i : Fin l) : key i ∈ names key :=
  Finset.mem_image_of_mem key (Finset.mem_univ _)

theorem card_le : (names key).card ≤ l := Finset.card_image_le.trans_eq (by simp)

def number (x : ℕ) := ((names key).filter fun y => y < x).card

theorem number_lt {x : ℕ} (hx : x ∈ names key) : number key x < (names key).card := by
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨x, hx, by simp⟩

theorem number_strict {x y : ℕ} (hx : x ∈ names key) (h : x < y) :
    number key x < number key y := by
  have hs : (names key).filter (· < x) ⊆ (names key).filter (· < y) := by
    intro i hi
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm, hi.trans h⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩, by simp⟩)

noncomputable def enumeration : names key ≃ Fin (names key).card := by
  let g : names key → Fin (names key).card := fun x => ⟨number key x, number_lt key x.property⟩
  have hg : StrictMono g := fun x _ h => number_strict key x.property h
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg.injective, by simp⟩)

noncomputable def slot (i : Fin l) := enumeration key ⟨key i, mem_names key i⟩

@[simp] theorem slot_val (i : Fin l) : (slot key i).val = number key (key i) := rfl

def compacted : List ℕ := List.ofFn fun i => number key (key i)

@[simp] theorem compacted_length : (compacted key).length = l := List.length_ofFn

variable {V E : Type*} {m : ℕ} (G : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ)

def endpoint : Fin (m+m) → V := Fin.addCases (G.src ∘ f) (G.dst ∘ f)

def values := name ∘ endpoint G f

/-- Repeated identifiers are allowed precisely for repeated endpoints. -/
def Faithful := ∀ i j, values G f name i = values G f name j → endpoint G f i = endpoint G f j

noncomputable def graph : LGraph (Fin (names (values G f name)).card) (Fin m) :=
  ⟨fun i => slot (values G f name) (i.castAdd m), fun i => slot (values G f name) (i.natAdd m)⟩

theorem compacted_graph :
    compacted (values G f name) = srcCells (graph G f name) ++ dstCells (graph G f name) := by
  rw [compacted, List.ofFn_add]
  rfl

theorem input_arrays :
    List.ofFn (values G f name) =
      (List.ofFn fun i => name (G.src (f i))) ++ (List.ofFn fun i => name (G.dst (f i))) := by
  rw [List.ofFn_add]
  congr 1 <;> apply congrArg List.ofFn <;> funext i <;> apply congrArg name
  · exact Fin.addCases_left (motive := fun _ => V)
      (left := G.src ∘ f) (right := G.dst ∘ f) i
  · exact Fin.addCases_right (motive := fun _ => V)
      (left := G.src ∘ f) (right := G.dst ∘ f) i

theorem presents (h : Faithful G f name) :
    ∃ v, Presents G (graph G f name) v f := by
  let k := values G f name
  have hn (x : names k) : ∃ j, k j = x.val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.property
    exact ⟨j, hj⟩
  choose pick hp using hn
  let v (i : Fin (names k).card) := endpoint G f (pick ((enumeration k).symm i))
  have he (i) : name (v i) = ((enumeration k).symm i).val := hp _
  have hv : Function.Injective v := fun i j hij => (enumeration k).symm.injective
    (Subtype.ext (by rw [← he, ← he, hij]))
  have hs (i : Fin (m+m)) : v (slot k i) = endpoint G f i := by
    apply h
    change k (pick ((enumeration k).symm (slot k i))) = k i
    rw [hp, slot, Equiv.symm_apply_apply]
  refine ⟨⟨v,hv⟩, ?_, ?_⟩
  · intro i
    change v (slot k (i.castAdd m)) = _
    rw [hs]
    simp [endpoint]
  · intro i
    change v (slot k (i.natAdd m)) = _
    rw [hs]
    exact Fin.addCases_right (motive := fun _ => V)
      (left := G.src ∘ f) (right := G.dst ∘ f) i

end GraphicMI.Ram.Compact
