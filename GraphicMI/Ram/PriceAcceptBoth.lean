module

public import GraphicMI.Ram.PriceAccept
public import GraphicMI.Ram.Arena

/-! A relocatable check of both forests on the same certificate bitmap. -/

@[expose] public section

namespace GraphicMI.Ram.PriceAccept
open WordRAM WordRAM.Sep WordRAM.Std SplitCheck

wram_def both (testP : ℕ) (n,r,m,i,j,k,l,out,base) {
  x := testP(n,m,i,j,out+m+m,base)
  y := testP(r,m,k,l,out+m+m,base+(m+m+m+m+2*n))
  return x*y
}

def code (f : ℕ) :=
  [both (f+1),one (f+2) (f+3) (f+4),copy,Restrict.pack,scan (f+5) (f+6) (f+7),
    ufInit,ufFind,ufUnion (f+6)]

def budget (n r m : ℕ) := cost n m + cost r m + 150

variable {n r m f W : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
    (H : LGraph (Fin r) (Fin m)) (B : ℕ) (C : Certified (Fin m))

theorem split (out : ℕ) :
    Assn.list out (payload (Equiv.refl _) B C) =
    Assn.list out (List.ofFn (codes (Equiv.refl _) B C.left)) *
    Assn.list (out+m) (List.ofFn (codes (Equiv.refl _) B C.right)) *
    Assn.list (out+m+m) (Restrict.bitmap C.forest) := by
  have h : C.forest.map (Equiv.refl _).symm.toEmbedding = C.forest := by ext; simp
  rw [payload,certificate,SplitCheck.fields,h,Assn.list_append,Assn.list_append,List.length_append,
    List.length_ofFn,List.length_ofFn,← Nat.add_assoc]
  rfl

noncomputable def spec (W : ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ) (out : ℕ) (base : ℕ),
    ⌜args = [n,r,m,i,j,k,l,out,base] ∧ out+m+m < 2^W ∧ base+space n m+space r m < 2^W⌝ *
    Assn.list i (srcCells G) * Assn.list j (dstCells G) *
    Assn.list k (srcCells H) * Assn.list l (dstCells H) *
    Assn.list out (payload (Equiv.refl _) B C) * Assn.free base (space n m+space r m)
  post _ args v := ⨆ (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ) (out : ℕ) (base : ℕ),
    ⌜args = [n,r,m,i,j,k,l,out,base] ∧ v = bit (G.Forest C.forest ∧ H.Forest C.forest)⌝ *
    Assn.list i (srcCells G) * Assn.list j (dstCells G) *
    Assn.list k (srcCells H) * Assn.list l (dstCells H) *
    Assn.list out (payload (Equiv.refl _) B C)

variable (hp : p.HasAt f (code f)) (hw : 2 < 2^W)
include hp hw

theorem linked (S : Finset (Fin m)) :
    Meets W p (f+1) ((oneSpec G S W).withCost fun _ _ => cost n m) := by
  apply one_meets G S (copyP := f+2) (packP := f+3) (scanP := f+4)
    (initP := f+5) (findP := f+6) (unionP := f+7) (by omega)
  · exact hp.get (i := 1) (by simp [code])
  · exact hp.get (i := 2) (by simp [code])
  · exact hp.get (i := 3) (by simp [code])
  · exact hp.get (i := 4) (by simp [code])
  · exact hp.get (i := 5) (by simp [code])
  · exact hp.get (i := 6) (by simp [code])
  · exact hp.get (i := 7) (by simp [code])

set_option maxHeartbeats 1600000 in
theorem meets :
    Meets W p f ((spec G H B C W).withCost fun _ _ => budget n r m) := by
  have hproc : p.procs[f]? = some (both (f+1)) := hp.head
  have hleft := linked G hp hw C.forest
  sep_enter u with hout hbase
  sep_apply split B C out
  sep_apply Assn.free_add' base (space n m) (space r m)
  sep_step from ()
  clear hleft
  have hright := linked H hp hw C.forest
  rw [show space n m = m+m+m+m+2*n from rfl] at hbase ⊢
  sep_step from ()
  subst x y
  have hmul := bit_mul (P := G.Forest C.forest) (Q := H.Forest C.forest)
  have hle := bit_le (G.Forest C.forest ∧ H.Forest C.forest)
  sep_apply (split B C out).symm
  unfold budget
  sep_run

end GraphicMI.Ram.PriceAccept
