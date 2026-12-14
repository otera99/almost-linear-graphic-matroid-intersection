module

public import GraphicMI.SavedFinal
public import GraphicMI.SolverOracle

/-!
# The test set of a unit-profit Algorithm 3 root

The child verifiers may reject. On acceptance they certify precisely
the projected root labels and turn the residual rank bound into equality.
-/

@[expose] public section

namespace GraphicMI

open LGraph ScaledSplit

universe v e
variable {V : Type v} {E : Type e} [Fintype E] [DecidableEq E]
  {k N b A : ℕ} (G : LGraph V E)

namespace LGraph

theorem SplitOracle.accepted_labels {G : LGraph V E} {Ω : Type*} [Fintype Ω] {M : ℕ}
    (Q : G.SplitOracle Ω N M A) (hk : 2 ≤ k) (hK : k ≤ N) {a : E → ℤ}
    (τ : Fin (Nat.clog 2 k - 1 + 1) → Ω) {B : G.Packed k}
    (h : Q.attempt hk hK a τ = some B) :
    let Z := Q.call Finset.univ k hk hK a (τ 0)
    B.labels = Z.left ∪ Z.right := by
  unfold attempt root at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

def rankFromRoot {B : G.Packed k}
    (Z : Finset (↥(Finset.univ : Finset E) ⊕ ↥(Finset.univ : Finset E)))
    (produce : (labels Z).card < Fintype.card ↥(Finset.univ : Finset E) →
      (G.subgraph Finset.univ).SavedRank (k / 2 + (k - k / 2)) (labels Z).card)
    (he : let f := Function.Embedding.subtype (· ∈ (Finset.univ : Finset E))
          B.labels = Z.toLeft.map f ∪ Z.toRight.map f)
    (hh : B.labels.card < Fintype.card E) : G.SavedRank k B.labels.card := by
  let f := Function.Embedding.subtype (· ∈ (Finset.univ : Finset E))
  have hcard : Fintype.card ↥(Finset.univ : Finset E) = Fintype.card E := by simp
  have heq : (labels Z).card = B.labels.card := by
    dsimp only at he
    rw [he, ← Finset.map_union, Finset.card_map]
    rfl
  let W := produce (heq.trans_lt (hh.trans_eq hcard.symm))
  exact (SavedRank.map (G := G) f hcard W).change (by omega) heq

variable [Fintype V] [DecidableEq V] (hg : G.Loopless)
  (hn : Fintype.card (E ⊕ E) ≤ N) (hk : 2 ≤ k) (hK : k ≤ N)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 220000

noncomputable def packTrialRank (τ : PackingTape E k N b A) {B : G.Packed k}
    (h : G.packTrial hg hn hk hK (fun _ => 1) b A τ = some B)
    (hh : B.labels.card < Fintype.card E) : G.SavedRank k B.labels.card := by
  let D := G.subgraph Finset.univ
  have hL : 0 < k / 2 := by omega
  have hR : 0 < k - k / 2 := by omega
  let t : RequestTape (Finset.univ : Finset E) k N (b+1) A := τ 0 (index Finset.univ hk hK)
  let produce := D.splitRunRank (G.subgraph_loopless hg Finset.univ)
    (request_size hn Finset.univ) hL hR t
  let Q := G.splitter hg hn (by omega) (b+1) A
  let Z := D.splitRun (G.subgraph_loopless hg Finset.univ)
    (request_size hn Finset.univ) hL hR (fun _ => 1) (b+1) A t
  have hlabels := Q.accepted_labels hk hK (a := fun _ => 1) τ (B := B) h
  refine rankFromRoot G (B := B) Z produce ?_ hh
  dsimp only
  exact hlabels

theorem packTrial_certificate (τ : PackingTape E k N b A) {B : G.Packed k}
    (h : G.packTrial hg hn hk hK (fun _ => 1) b A τ = some B)
    (hh : B.labels.card < Fintype.card E) :
    let J := (G.packTrialRank hg hn hk hK τ h hh).test
    B.labels.card = Fintype.card E - J.card + k * G.rank J :=
  (G.packTrialRank hg hn hk hK τ h hh).tight B.blocks.packing

variable (F : ScaledSolver.{max v e})

noncomputable def _root_.GraphicMI.ScaledSolver.packTrialRank
    (τ : PackingTape E k N b A) {B : G.Packed k}
    (h : F.packTrial G hg hn hk hK (fun _ => 1) b A τ = some B)
    (hh : B.labels.card < Fintype.card E) : G.SavedRank k B.labels.card := by
  let D := G.subgraph Finset.univ
  have hL : 0 < k / 2 := by omega
  have hR : 0 < k - k / 2 := by omega
  let t : RequestTape (Finset.univ : Finset E) k N (b+1) A := τ 0 (index Finset.univ hk hK)
  let produce := F.splitRunRank D (G.subgraph_loopless hg Finset.univ)
    (request_size hn Finset.univ) hL hR t
  let Q := F.oracle G hg hn (by omega) (b+1) A
  let Z := F.splitRun D (G.subgraph_loopless hg Finset.univ)
    (request_size hn Finset.univ) hL hR (fun _ => 1) (b+1) A t
  have hlabels := Q.accepted_labels hk hK (a := fun _ => 1) τ (B := B) h
  refine rankFromRoot G (B := B) Z produce ?_ hh
  dsimp only
  exact hlabels

theorem _root_.GraphicMI.ScaledSolver.packTrial_certificate
    (τ : PackingTape E k N b A) {B : G.Packed k}
    (h : F.packTrial G hg hn hk hK (fun _ => 1) b A τ = some B)
    (hh : B.labels.card < Fintype.card E) :
    let J := (F.packTrialRank G hg hn hk hK τ h hh).test
    B.labels.card = Fintype.card E - J.card + k * G.rank J :=
  (F.packTrialRank G hg hn hk hK τ h hh).tight B.blocks.packing

end LGraph
end GraphicMI
