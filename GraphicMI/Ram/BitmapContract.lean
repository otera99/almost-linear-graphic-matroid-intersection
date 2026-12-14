module

public import GraphicMI.Ram.DenseCheck
public import GraphicMI.Ram.ColorEmit

/-! A deterministic checker for the raw certificate emitted by the
arboricity algorithm. One bit per endpoint occurrence is checked even
when the same vertex appears many times. -/

@[expose] public section
namespace GraphicMI.Ram.Bitmap
open WordRAM WordRAM.Sep WordRAM.Std

variable {m n : ℕ} (G : LGraph (Fin n) (Fin m))

def Valid (a : ℕ) (xs : List ℕ) :=
  xs = ColorPath.bitmap G (ColorPath.decoded G xs) ∧
  (0 < m → G.Dense (a-1) (ColorPath.decoded G xs))

open Classical in
noncomputable def bit (a : ℕ) (xs : List ℕ) := if Valid G a xs then 1 else 0

theorem bit_iff (a : ℕ) (xs : List ℕ) : bit G a xs = 1 ↔ Valid G a xs := by simp [bit]

theorem bit_le (a : ℕ) (xs : List ℕ) : bit G a xs ≤ 1 := by
  unfold bit; split <;> decide

wram_def mark (l,s,b,u) {
  j := 0
  for i in 0 .. l {
    if mem[b+i] == 1 {
      if mem[u+mem[s+i]] == 0 {
        mem[u+mem[s+i]] := 1
        j := j+1
      }
    }
  }
  return j
}

wram_def agree (l,s,b,u) {
  for i in 0 .. l {
    if mem[b+i] == mem[u+mem[s+i]] { skip } else { return 0 }
  }
  return 1
}

wram_def check (markP agreeP edgeP judgeP : ℕ) (m,a,s,b,u) {
  if m == 0 { return 1 }
  j := markP(m+m,s,b,u)
  v := agreeP(m+m,s,b,u)
  if v == 0 { return 0 }
  r := edgeP(m,s,s+m,u)
  z := judgeP(a-1,j,r)
  return z
}

def code (f : ℕ) :=
  [check (f+1) (f+2) (f+3) (f+4),mark,agree,Density.edges,Density.judge]

@[simp] theorem code_length (f : ℕ) : (code f).length = 5 := rfl

theorem clean (f : ℕ) : ∀ s ∈ code f, s.NoRand := by
  intro s hs
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

def time (m : ℕ) := 400*m+350

noncomputable def spec (xs : List ℕ) (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (s : ℕ) (b : ℕ) (u : ℕ),
    ⌜args = [m,a,s,b,u] ∧ a ≤ m ∧ s+m+m < 2^w ∧ 2*m*m+2 < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G) * Assn.list b xs * Assn.free u n
  post _ args v := ⨆ (a : ℕ) (s : ℕ) (b : ℕ) (u : ℕ),
    ⌜args = [m,a,s,b,u] ∧ v = bit G a xs⌝ *
    Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G) * Assn.list b xs

end GraphicMI.Ram.Bitmap
