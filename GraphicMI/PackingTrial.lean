module

public import GraphicMI.SplitRequest
public import GraphicMI.SplitRecursion
public import Mathlib.Logic.Equiv.Prod

/-!
# Algorithm 3 with indexed forest output

The probability space supplies a random tape for each possible request.
Only the requests reached at that depth consume randomness. The table is
a mathematical coupling of these choices, not a data structure to allocate.
The union bound allows any joint distribution of sibling calls with the
specified marginals.
-/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E : Type*} {N b A k : ℕ}

abbrev RequestIndex (E : Type*) (N : ℕ) := Finset E × {i : Fin (N+1) // 2 ≤ i.val}

def index (S : Finset E) (hl : 2 ≤ k) (hk : k ≤ N) : RequestIndex E N :=
  (S,⟨⟨k,by omega⟩,hl⟩)

abbrev RandomLayer (E : Type*) (N b A : ℕ) :=
  (i : RequestIndex E N) → RequestTape i.1 i.2.val.val N b A

instance layer_nonempty (E : Type*) (N b A : ℕ) : Nonempty (RandomLayer E N b A) :=
  ⟨fun i => Classical.choice (request_nonempty i.1 i.2.property N b A)⟩

variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] (G : LGraph V E)

/-- Invoke the actual two-branch network on the requested restriction. -/
noncomputable def splitter (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
    (hN : 0 < N) (b A : ℕ) :
    G.SplitOracle (RandomLayer E N b A) N (N ^ b) A where
  call S _ hl hk a ω := G.request hg hn S hl a (ω (index S hl hk))
  failures S k hl hk a ha := by
    let i := index S hl hk
    let T (j : RequestIndex E N) := RequestTape j.1 j.2.val.val N b A
    exact Risk.project (Equiv.piSplitAt i T) (G.request_failures hg hn S hl hN a ha b)

/-- A depth uses fresh perturbations and scaled update choices. -/
abbrev PackingTape (E : Type*) (k N b A : ℕ) :=
  Fin (Nat.clog 2 k - 1 + 1) → RandomLayer E N (b+1) A

noncomputable def packTrial (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
    (hl : 2 ≤ k) (hk : k ≤ N) (a : E → ℤ) (b A : ℕ) :
    PackingTape E k N b A → Option (G.Packed k) :=
  (G.splitter hg hn (by omega) (b+1) A).attempt hl hk a

variable (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N) (hl : 2 ≤ k) (hk : k ≤ N)
  {a : E → ℤ}

theorem packTrial_exact (τ : PackingTape E k N b A) {B : G.Packed k}
    (h : G.packTrial hg hn hl hk a b A τ = some B) : B.Optimal a :=
  (G.splitter hg hn (by omega) (b+1) A).root_exact hl hk τ h

theorem packTrial_guarantee (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.packTrial hg hn hl hk a b A) (Packed.Optimal a) (N ^ b) :=
  (G.splitter hg hn (by omega) (b+1) A).guarantee hl hk (by omega) hb hk rfl hA ha

end GraphicMI.LGraph
