module

public import GraphicMI.AdaptivePair

/-!
# Solver-level sparse random tapes

The actual packing and double-packing solvers retain their exact
successful answers and rejection bounds when the complete layer
table is replaced by sequential prefix reads.
-/

@[expose] public section

namespace GraphicMI.ScaledSolver

open LGraph LGraph.LocalSplit Adaptive WordRAM Restart
open scoped ENNReal

set_option synthInstance.maxSize 2048

universe v e
variable {V W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E] {N b A k l : ℕ}
  (F : ScaledSolver.{max v e}) (G : LGraph V E) (H : LGraph W E)

section Packing

abbrev PackCells (E : Type e) (k N b A : ℕ) :=
  Cell (E := E) (N := N) (d := Nat.clog 2 k - 1 + 1) (b+1) A

noncomputable def packTree (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
    (hk : 2 ≤ k) (hK : k ≤ N) (a : E → ℤ) (b A : ℕ) :
    Tree (PackCells E k N b A) (Option (G.Packed k)) :=
  (LocalSplit.solver G hg hn (by omega) (b+1) A F).root hk hK a (Nat.clog 2 k - 1)

variable (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N) (hk : 2 ≤ k) (hK : k ≤ N)
  (a : E → ℤ) (P : Source (PackCells E k N b A))

noncomputable def packOnline (ω : Bits) :=
  (F.packTree G hg hn hk hK a b A).online P [] ω

theorem packOnline_realized :
    ∀ᵐ ω ∂coins, ∃ q, (F.packTree G hg hn hk hK a b A).read P [] ω =
      some (q,F.packOnline G hg hn hk hK a P ω) :=
  Tree.realized P _ []

theorem packOnline_law (B : Option (G.Packed k) → Prop) :
    coins {ω | B (F.packOnline G hg hn hk hK a P ω)} =
      uniform (PackingTape E k N b A) {τ | B (F.packTrial G hg hn hk hK a b A τ)} :=
  (LocalSplit.solver G hg hn (by omega) (b+1) A F).root_law hk hK a (Nat.clog 2 k - 1) P B

theorem packOnline_exact {ω : Bits} {B : G.Packed k}
    (h : F.packOnline G hg hn hk hK a P ω = some B) : B.Optimal a := by
  let D := LocalSplit.solver G hg hn (by omega) (b+1) A F
  obtain ⟨τ,hτ⟩ := (D.root hk hK a (Nat.clog 2 k - 1)).online_table P ω
  rw [D.root_eval] at hτ
  exact (F.oracle G hg hn (by omega) (b+1) A).root_exact hk hK (layers τ) (hτ.trans h)

theorem packOnline_reject (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ i, a i ≤ (A : ℤ)) :
    coins {ω | F.packOnline G hg hn hk hK a P ω = none} ≤ ((N^b : ℕ) : ℝ≥0∞)⁻¹ :=
  (F.packOnline_law G hg hn hk hK a P (· = none)).le.trans
    (PrefixSampler.restart_reject (F.pack_guarantee G hg hn hk hK hb hA ha))

/-- Size of the full observed transcript, counting repeated lookups too. -/
theorem packOnline_size (ω : Bits) :
    let log := ((F.packTree G hg hn hk hK a b A).logged.online P [] ω).2
    (log.map (fun z => cellSize z.1)).sum ≤ Nat.clog 2 k * Fintype.card E + (k-1) := by
  let D := LocalSplit.solver G hg hn (by omega) (b+1) A F
  let t := D.root hk hK a (Nat.clog 2 k - 1)
  obtain ⟨τ,hτ⟩ := t.logged.online_table P ω
  change ((t.logged.online P [] ω).2.map fun z => cellSize z.1).sum ≤ _
  rw [← hτ]
  have hs := D.root_size hk hK a (Nat.clog 2 k - 1) τ
  exact hs.trans (by rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)])

end Packing

section Pair

variable (hn : 2 * Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l) (hkl : k+l ≤ N)
  (a : E → ℤ) [NeZero k] [NeZero l]
  (S : PrefixSampler (FirstTape (G.Live H) k l N b A))
  (P : Source (PairCells (G.Live H) N b A))

noncomputable def bothOnline (ω : Bits) : Option (G.DoublePacking H k l) :=
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let hN : Fintype.card (G.Live H) ≤ N := (G.live_card H).trans (by omega)
  let Q := L.pairSchedule R (G.left_loopless H) (G.right_loopless H) hN hk hl
  let B := LocalSplit.solver L (G.left_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
  let C := LocalSplit.solver R (G.right_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
  (B.verifyOnline C (Q.plan F) (G.liveProfit H a) S P ω).map (G.restoreBoth H)

theorem bothOnline_law (B : Option (G.DoublePacking H k l) → Prop) :
    coins {ω | B (F.bothOnline G H hn hk hl hkl a S P ω)} =
      uniform (PairInput (G.Live H) k l N b A) {τ | B (F.both G H hn hk hl hkl a b A τ)} := by
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let hN : Fintype.card (G.Live H) ≤ N := (G.live_card H).trans (by omega)
  let Q := L.pairSchedule R (G.left_loopless H) (G.right_loopless H) hN hk hl
  let X := LocalSplit.solver L (G.left_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
  let Y := LocalSplit.solver R (G.right_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
  exact X.verifyOnline_law Y (Q.plan F) (G.liveProfit H a) S P
    (fun z => B (z.map (G.restoreBoth H)))

theorem bothOnline_exact {ω : Bits} {B : G.DoublePacking H k l}
    (h : F.bothOnline G H hn hk hl hkl a S P ω = some B) : B.Optimal a := by
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let hN : Fintype.card (G.Live H) ≤ N := (G.live_card H).trans (by omega)
  let Q := L.pairSchedule R (G.left_loopless H) (G.right_loopless H) hN hk hl
  let X := LocalSplit.solver L (G.left_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
  let Y := LocalSplit.solver R (G.right_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
  obtain ⟨C,hC,rfl⟩ := Option.map_eq_some_iff.mp h
  exact G.restoreBoth_optimal H C
    (X.verifyOnline_exact Y (Q.plan F) (G.liveProfit H a) S P hN (ω := ω) hC)

theorem bothOnline_reject (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ i, a i ≤ (A : ℤ)) :
    coins {ω | F.bothOnline G H hn hk hl hkl a S P ω = none} ≤ ((N^b : ℕ) : ℝ≥0∞)⁻¹ :=
  (F.bothOnline_law G H hn hk hl hkl a S P (· = none)).le.trans
    (PrefixSampler.restart_reject (F.both_guarantee G H hn hk hl hkl hb hA ha))

end Pair
end GraphicMI.ScaledSolver
