module

public import GraphicMI.DenseSet
public import GraphicMI.Ram.CompactNames
public import GraphicMI.Ram.RestrictOrder

/-!
# Dense sets in numbered graphs

For the full edge list, deleting isolated vertices does not affect an
internal edge count. In a loopless graph a strict density certificate
necessarily contains a pair of distinct incident vertices.
-/

@[expose] public section

namespace GraphicMI.Ram.Density

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m))

def ends := Compact.endpoint G (Function.Embedding.refl _)

theorem ends_left (e : Fin m) : ends G (e.castAdd m) = G.src e := by
  simp [ends,Compact.endpoint]

theorem ends_right (e : Fin m) : ends G (e.natAdd m) = G.dst e :=
  Fin.addCases_right (motive := fun _ => Fin n)
    (left := G.src ∘ Function.Embedding.refl _) (right := G.dst ∘ Function.Embedding.refl _) e

theorem ends_columns : List.ofFn (fun i => (ends G i).val) = srcCells G ++ dstCells G :=
  Compact.input_arrays G (Function.Embedding.refl _) Fin.val

theorem small (h : Function.Surjective (ends G)) : n ≤ m+m := by
  simpa using Fintype.card_le_of_surjective _ h

variable {V E : Type*} {H : LGraph V E} {f : Fin m ↪ E} {v : Fin n ↪ V}

theorem raw_names (h : Presents H G v f) (name : V → ℕ) :
    List.ofFn ((name ∘ v) ∘ ends G) = List.ofFn (Compact.values H f name) := by
  rw [Compact.input_arrays H f name]
  change List.ofFn (Compact.values G (Function.Embedding.refl _) (name ∘ v)) = _
  rw [Compact.input_arrays]
  simp only [Function.comp_apply,Function.Embedding.refl_apply,h.src,h.dst]

theorem compact_incident (H : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ) :
    Function.Surjective (ends (Compact.graph H f name)) := by
  let key := Compact.values H f name
  intro i
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((Compact.enumeration key).symm i).property
  have he : Compact.slot key j = i := by
    apply (Compact.enumeration key).symm.injective
    rw [Compact.slot, Equiv.symm_apply_apply]
    exact Subtype.ext hj
  refine ⟨j,?_⟩
  cases j using Fin.addCases with
  | left e => rw [ends_left]; exact he
  | right e => rw [ends_right]; exact he

theorem incident {i : Fin n} (h : Function.Surjective (ends G)) :
    ∃ e, G.src e = i ∨ G.dst e = i := by
  obtain ⟨j,rfl⟩ := h i
  cases j using Fin.addCases with
  | left e => exact ⟨e,.inl (ends_left G e).symm⟩
  | right e => exact ⟨e,.inr (ends_right G e).symm⟩

theorem name_injective (h : Presents H G v f) (hs : Function.Surjective (ends G))
    {name : V → ℕ} (hn : Compact.Faithful H f name) : Function.Injective (name ∘ v) := by
  have ex (i : Fin n) : ∃ j, v i = Compact.endpoint H f j := by
    obtain ⟨e,he|he⟩ := incident G (i := i) hs
    · refine ⟨e.castAdd m,?_⟩
      rw [← he,h.src]
      simp [Compact.endpoint]
    · refine ⟨e.natAdd m,?_⟩
      rw [← he,h.dst]
      exact (Fin.addCases_right (motive := fun _ => V) (left := H.src ∘ f)
        (right := H.dst ∘ f) e).symm
  intro i j hij
  obtain ⟨a,ha⟩ := ex i
  obtain ⟨b,hb⟩ := ex j
  apply v.injective
  rw [ha,hb]
  apply hn
  exact (congrArg name ha.symm).trans (hij.trans (congrArg name hb))

variable [Fintype E] [DecidableEq V] {k : ℕ}

theorem internal_map (h : Presents H G v f) (hf : Function.Surjective f) (S : Finset (Fin n)) :
    (G.internal S).map f = H.internal (S.map v) := by
  ext e
  obtain ⟨i,rfl⟩ := hf e
  simp [← h.src,← h.dst]

theorem dense_iff (h : Presents H G v f) (hf : Function.Surjective f) (S : Finset (Fin n)) :
    G.Dense k S ↔ H.Dense k (S.map v) := by
  simp only [LGraph.Dense,← internal_map G h hf,Finset.card_map]

def select (v : Fin n ↪ V) (U : Finset V) := Finset.univ.filter fun i => v i ∈ U

theorem select_sub (v : Fin n ↪ V) (U : Finset V) :
    (select v U).map v ⊆ U := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact (Finset.mem_filter.mp hi).2

theorem internal_select (h : Presents H G v f) (hf : Function.Surjective f) (U : Finset V) :
    (G.internal (select v U)).map f = H.internal U := by
  ext e
  obtain ⟨i,rfl⟩ := hf e
  simp [select,h.src,h.dst]

theorem dense_select (h : Presents H G v f) (hf : Function.Surjective f) (hg : H.Loopless)
    {U : Finset V} (hu : H.Dense k U) : G.Dense k (select v U) := by
  have hcard : (select v U).card ≤ U.card := by
    simpa using Finset.card_le_card (select_sub v U)
  have he := hu.2
  rw [← internal_select G h hf,Finset.card_map] at he
  refine ⟨?_,(Nat.mul_le_mul_left k (Nat.sub_le_sub_right hcard 1)).trans_lt he⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt he)
  obtain ⟨hx,hy⟩ := G.mem_internal.mp hi
  exact Finset.one_lt_card.mpr ⟨_,hx,_,hy,fun he =>
    hg (f i) ((h.src i).symm.trans ((congrArg v he).trans (h.dst i)))⟩

end GraphicMI.Ram.Density
