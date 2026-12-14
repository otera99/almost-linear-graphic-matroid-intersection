module

public import GraphicMI.Ram.BitmapContract
public import GraphicMI.Ram.PeelContract
public import GraphicMI.Ram.RawEntry

/-!
# Bounding direct addressing in the linear certificate verifier

Drop the unused tail of the vertex range. Every endpoint word stays
unchanged, even on noncanonical candidate certificates. The resulting
address bound uses only labels occurring in the input.
-/

@[expose] public section
namespace GraphicMI.Ram.Trim
open Density ColorPath

variable {m n e : ℕ} (G : LGraph (Fin n) (Fin m))

def size : ℕ := Finset.univ.sup fun i => (ends G i).val+1

theorem size_le (h : Raw.Names G m e) : size G ≤ (m+2)^(e+1)+1 := by
  apply Finset.sup_le
  intro i _
  cases i using Fin.addCases with
  | left j => rw [ends_left]; exact Nat.add_le_add_right (h j).1 _
  | right j => rw [ends_right]; exact Nat.add_le_add_right (h j).2 _

theorem size_le_n : size G ≤ n :=
  Finset.sup_le fun i _ => (ends G i).isLt

theorem fits (i : Fin (m+m)) : (ends G i).val < size G :=
  Finset.le_sup (f := fun j => (ends G j).val+1) (Finset.mem_univ i)

def graph : LGraph (Fin (size G)) (Fin m) :=
  ⟨fun i => ⟨(G.src i).val, by simpa only [ends_left] using fits G (i.castAdd m)⟩,
   fun i => ⟨(G.dst i).val, by simpa only [ends_right] using fits G (i.natAdd m)⟩⟩

def embed : Fin (size G) ↪ Fin n :=
  ⟨fun i => ⟨i.val, i.isLt.trans_le (size_le_n G)⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)⟩

theorem presents : Presents G (graph G) (embed G) (.refl _) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem src : srcCells (graph G) = srcCells G := rfl
theorem dst : dstCells (graph G) = dstCells G := rfl

theorem loopless (hg : G.Loopless) : (graph G).Loopless :=
  fun i h => hg i (congrArg (embed G) h)

theorem forest (S : Finset (Fin m)) : (graph G).Forest S ↔ G.Forest S := by
  simpa using (presents G).forest_iff S

theorem peel (a : ℕ) (xs : List ℕ) :
    Peel.valid (graph G) a xs ↔ Peel.valid G a xs := by
  simp only [Peel.valid, forest]

theorem ends_eq (i : Fin (m+m)) : embed G (ends (graph G) i) = ends G i := by
  cases i using Fin.addCases with
  | left j => rw [ends_left,ends_left]; rfl
  | right j => rw [ends_right,ends_right]; rfl

theorem decoded_eq (xs : List ℕ) : (decoded (graph G) xs).map (embed G) = decoded G xs := by
  ext x
  simp only [decoded,Finset.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,(ends_eq G i).symm⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,⟨i,hi,rfl⟩,ends_eq G i⟩

theorem bitmap_eq (S : Finset (Fin (size G))) :
    ColorPath.bitmap (graph G) S = ColorPath.bitmap G (S.map (embed G)) := by
  unfold ColorPath.bitmap
  congr 1
  funext i
  simp only [← ends_eq G i,Finset.mem_map']

theorem valid (a : ℕ) (xs : List ℕ) :
    Bitmap.Valid (graph G) a xs ↔ Bitmap.Valid G a xs := by
  rw [Bitmap.Valid,Bitmap.Valid,bitmap_eq,dense_iff (graph G) (presents G)
    (fun i => ⟨i,rfl⟩),decoded_eq]

end GraphicMI.Ram.Trim
