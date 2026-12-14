module

public import GraphicMI.Ram.IndexedValidateData

/-! Deterministic linear-time verifier interface for the output color
column of constructive arboricity. The column is not assumed valid. -/

@[expose] public section
namespace GraphicMI.Ram.Peel
open WordRAM WordRAM.Sep Indexed.Validate

variable {m n : ℕ} (G : LGraph (Fin n) (Fin m)) (a : ℕ) (xs : List ℕ)

def valid :=
  (∀ i : Fin m, 1 ≤ xs.getD i.val 0 ∧ xs.getD i.val 0 ≤ a) ∧
  ∀ j : Fin a, G.Forest (Finset.univ.filter fun i => xs.getD i.val 0 = j.val+1)

def space (n m a : ℕ) := 2*m+((a+1)*n+1)

def width (n m a : ℕ) := m*(2*(m+1))+6*m+2*((a+1)*n+1)+10

noncomputable def checkSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (c : ℕ) (out : ℕ), ⌜args = [n,m,a,s,t,c,out] ∧ out+space n m a < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) * Assn.list c xs *
    Assn.free out (space n m a)
  post _ args r := ⨆ (s : ℕ) (t : ℕ) (c : ℕ) (out : ℕ), ⌜args = [n,m,a,s,t,c,out] ∧ r = bit (valid G a xs)⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) * Assn.list c xs

def time (m : ℕ) := 750*m+300

def Checks (impl : ℕ → List Stmt) :=
  ∀ {p : Program} {w f n m : ℕ} (G : LGraph (Fin n) (Fin m)) (a : ℕ) (xs : List ℕ),
    G.Loopless → a ≤ m → xs.length = m → width n m a < 2^w →
      p.HasAt f (impl f) → Meets w p f ((checkSpec G a xs w).withCost fun _ _ => time m)

end GraphicMI.Ram.Peel
