module

public import GraphicMI.Ram.Rank
public import GraphicMI.Ram.Weighted
public import GraphicMI.Ram.RestrictOrder

/-!
# Score order for the one-forest algorithm

Reusing the label order generated in rank preprocessing avoids a second
sort. Zero score suppresses a selected label in the final bitmap.
-/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank

variable {n m : ℕ} (q : Queries)

def index (m : ℕ) : Fin m ↪ Fin m where
  toFun i := ⟨(order q m)[i.val]'(by simp), Rank.index_lt q m i i.isLt⟩
  inj' := by
    intro i j h
    have hd := (perm q m).nodup_iff.mpr List.nodup_range
    exact Fin.ext (hd.getElem_inj_iff.mp (congrArg Fin.val h))

@[simp] theorem index_val (i : Fin m) :
    (index q m i).val = (order q m)[i.val]'(by simp) := rfl

theorem index_surj : Function.Surjective (index q m) :=
  Finite.surjective_of_injective (index q m).injective

theorem rank_mono (hq : Total q) (i j : Fin m) (hij : i ≤ j) :
    rank q m (index q m j) ≤ rank q m (index q m i) := by
  have he : q.cmp (index q m i) (index q m j) := hq.ordered _ _ hij
  have h (L : List ℕ) :
      (L.filter (q.cmp (index q m j))).length ≤ (L.filter (q.cmp (index q m i))).length := by
    induction L with
    | nil => exact le_rfl
    | cons x xs ih =>
      have hh := hq.trans _ _ x he
      simp only [List.filter_cons]
      split <;> split <;> simp_all
      omega
  unfold rank
  have := h (List.range m)
  omega

variable (H : LGraph (Fin n) (Fin m))

def sorted := H.restrict (index q m)

noncomputable def chosen := ((selected (sorted q H) m).map (index q m)).filter
  fun i : Fin m => 0 < rank q m i

theorem mem_chosen (j : Fin m) :
    index q m j ∈ chosen q H ↔
      j ∈ selected (sorted q H) m ∧ 0 < rank q m (index q m j) := by
  simp [chosen]

theorem optimal {V E : Type*} {G : LGraph V E} {v : Fin n ↪ V}
    {f : Fin m ≃ E} (h : Presents G H v f.toEmbedding)
    (hq : Total q) (u : E → ℤ) (hu : ∀ i : Fin m, rank q m i = (u (f i)).toNat) :
    let S := (chosen q H).map f.toEmbedding
    G.Forest S ∧ ∀ T, G.Forest T → (∑ e ∈ T, u e) ≤ ∑ e ∈ S, u e := by
  let p := (index q m).trans f.toEmbedding
  have hp : Presents G (sorted q H) v p :=
    ⟨fun i => h.src (index q m i),fun i => h.dst (index q m i)⟩
  have he : (chosen q H).map f.toEmbedding =
      ((selected (sorted q H) m).map p).filter (fun e => 0 < u e) := by
    unfold chosen p
    conv_rhs => rw [← Finset.map_map,Finset.filter_map]
    simp [hu]
  dsimp only
  rw [he]
  apply hp.weighted_int
  · intro i j hij hj
    have hr := rank_mono q hq i j hij
    rw [hu,hu] at hr
    change 0 < u (f (index q m j)) at hj
    change u (f (index q m j)) ≤ u (f (index q m i))
    omega
  · intro e _
    exact (f.surjective.comp (index_surj q)) e

end GraphicMI.Ram.Single
