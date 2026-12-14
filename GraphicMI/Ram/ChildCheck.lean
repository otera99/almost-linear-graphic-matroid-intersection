module

public import GraphicMI.Ram.ChildAcceptance

/-! # Constant-time acceptance decisions at a leaf, an internal node, or a root -/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep LGraph

wram_def leaf (k,slot) {
  if k == 1 {
    if mem[slot] == mem[slot+1] { return 1 }
  }
  return 0
}

wram_def node (mode,n,c,d,a,b) {
  if mode {
    if c+d == n { return a*b }
    return 0
  }
  return a*b
}

def leafSpec (k c r answer : ℕ) : Spec Unit where
  pre _ args := ⨆ slot : ℕ,
    ⌜args = [k,slot]⌝ * (slot ↦ c) * (slot+1 ↦ r)
  post _ args y := ⨆ slot : ℕ,
    ⌜args = [k,slot] ∧ y = answer⌝ * (slot ↦ c) * (slot+1 ↦ r)

def nodeSpec (mode n c d a b answer : ℕ) : Spec Unit where
  pre _ args := ⌜args = [mode,n,c,d,a,b]⌝
  post _ args y := ⌜args = [mode,n,c,d,a,b] ∧ y = answer⌝

variable {w f k c d n r a b mode : ℕ} {p : Program}

theorem leaf_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some leaf) :
    Meets w p f ((leafSpec k c r (leafResult k c r)).withCost fun _ _ => 32) := by
  sep_enter
  unfold leafResult
  split <;> sep_run

theorem node_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some node)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : mode ≠ 0 → c+d ≤ n) :
    Meets w p f ((nodeSpec mode n c d a b (verdict mode n c d a b)).withCost
      fun _ _ => 32) := by
  have hm : a*b ≤ 1 := Nat.mul_le_mul ha hb
  sep_enter
  unfold verdict
  split <;> sep_run

variable {V W E : Type*} [DecidableEq E] {G : LGraph V E} {H : LGraph W E}
  {S : Finset E} {l : ℕ} {profit : E → ℤ}
  (Z : G.SplitAnswer S k profit) (L : Option (G.Blocks (k/2) Z.left))
  (R : Option (G.Blocks (k-k/2) Z.right))

omit [DecidableEq E] in
theorem atLeaf_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some leaf) :
    Meets w p f ((leafSpec k S.card (G.rank S) (status (SplitOracle.atLeaf G k S))).withCost
      fun _ _ => 32) := by
  rw [atLeaf_status]
  exact leaf_meets hw hp

theorem assemble_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some node) :
    Meets w p f ((nodeSpec 1 S.card Z.left.card Z.right.card (status L) (status R)
      (status (SplitOracle.assemble Z L R))).withCost fun _ _ => 32) := by
  rw [assemble_status]
  refine node_meets hw hp (status_le _) (status_le _) fun _ => ?_
  rw [← Finset.card_union_of_disjoint Z.disjoint]
  exact Finset.card_le_card Z.inside

theorem join_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some node) :
    Meets w p f ((nodeSpec 0 S.card Z.left.card Z.right.card (status L) (status R)
      (status (Z.join L R))).withCost fun _ _ => 32) := by
  rw [join_status]
  exact node_meets hw hp (status_le _) (status_le _) fun h => (h rfl).elim

omit [DecidableEq E] in
theorem combine_meets (X : Option (G.Blocks k S)) (Y : Option (H.Blocks l S))
    (hw : 1 < 2^w) (hp : p.procs[f]? = some node) :
    Meets w p f ((nodeSpec 0 n S.card S.card (status X) (status Y)
      (status (DoublePacking.combine S X Y))).withCost fun _ _ => 32) := by
  have he : status (DoublePacking.combine S X Y) =
      verdict 0 n S.card S.card (status X) (status Y) := by cases X <;> cases Y <;> rfl
  rw [he]
  exact node_meets hw hp (status_le _) (status_le _) fun h => (h rfl).elim

end GraphicMI.Ram.Child
