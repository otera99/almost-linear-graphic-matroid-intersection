module

public import GraphicMI.Ram.ArborContract

/-! The endpoint ColorPath.bitmap decodes to an original dense vertex set. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open LGraph Fresh.Arbor Density ColorPath

variable {m n k : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}

theorem vertices_le (G : LGraph (Fin n) (Fin m)) : vertices G ≤ m+m := Compact.card_le _

theorem loopless (hg : G.Loopless) : (graph G).Loopless := by
  obtain ⟨v,hv⟩ := presents G
  intro e he
  exact hg e ((hv.src e).symm.trans ((congrArg v he).trans (hv.dst e)))

theorem maximum_compressed (hm : G.MaximumPacking k S) : (graph G).MaximumPacking k S := by
  obtain ⟨v,hv⟩ := presents G
  constructor
  · exact (hv.packing k S).mpr (by simpa using hm.1)
  intro F hF
  exact hm.2 F (by simpa using (hv.packing k F).mp hF)

theorem colors (B : G.Blocks k S) :
    ColorPublisher.colors (compressed B) = ColorPublisher.colors B := rfl

theorem bitmap_lift (v : Fin (vertices G) ↪ Fin n)
    (hv : Presents G (graph G) v (.refl _)) (U : Finset (Fin (vertices G))) :
    ColorPath.bitmap (graph G) U = ColorPath.bitmap G (U.map v) := by
  have he (i) : v (ends (graph G) i) = ends G i := by
    cases i using Fin.addCases with
    | left j => rw [ends_left,ends_left]; exact hv.src j
    | right j => rw [ends_right,ends_right]; exact hv.dst j
  unfold ColorPath.bitmap
  congr 1
  funext i
  simp only [←he,Finset.mem_map']

theorem decode_lift (v : Fin (vertices G) ↪ Fin n)
    (hv : Presents G (graph G) v (.refl _)) (U : Finset (Fin (vertices G))) :
    decoded G (ColorPath.bitmap (graph G) U) = U.map v := by
  rw [bitmap_lift v hv]
  apply ColorPath.decode
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨e,he|he⟩ := incident (graph G) (i := i)
    (compact_incident G (Function.Embedding.refl _) Fin.val)
  · exact ⟨e.castAdd m,by rw [ends_left,←he]; exact (hv.src e).symm⟩
  · exact ⟨e.natAdd m,by rw [ends_right,←he]; exact (hv.dst e).symm⟩

theorem mask_dense (B : Boundary G) (h : B.Valid) (hg : G.Loopless) (hm : 0 < m) :
    G.Dense (B.hi-1) (decoded G (mask B.low.blocks)) := by
  obtain ⟨v,hv⟩ := presents G
  rw [mask,dite_eq_left (h.short hm),decode_lift v hv]
  refine (dense_iff (graph G) hv (fun e => ⟨e,rfl⟩) _).mp ?_
  apply ColorPath.dense _ _ (maximum_compressed h.maximum) (loopless hg)
  exact (ColorPath.finds (compressed B.low.blocks) (h.short hm)).choose_spec.2

theorem mask_canonical (B : Boundary G) (h : B.Valid) (hm : 0 < m) :
    mask B.low.blocks = ColorPath.bitmap G (decoded G (mask B.low.blocks)) := by
  obtain ⟨v,hv⟩ := presents G
  rw [mask,dite_eq_left (h.short hm),decode_lift v hv,bitmap_lift v hv]

end GraphicMI.Ram.ArborTrial
