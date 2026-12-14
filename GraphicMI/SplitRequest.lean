module

public import GraphicMI.SplitOracle
public import GraphicMI.ScaledRun

/-! Apply the split theorem to exactly the requested set of edges. -/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E : Type*} [DecidableEq E] {N A k b : ℕ}

abbrev RequestTape (S : Finset E) (k N b A : ℕ) :=
  ScaledInput (↥S ⊕ ↥S) (scaledAlphabet (k/2) (k-k/2) N) N b A

omit [DecidableEq E] in
theorem request_nonempty (S : Finset E) (hk : 2 ≤ k) (N b A : ℕ) :
    Nonempty (RequestTape S k N b A) := by
  let _ : NeZero (scaledAlphabet (k/2) (k-k/2) N) :=
    ⟨(scaledAlphabet_pos (by omega) (by omega) N).ne'⟩
  infer_instance

variable [Fintype V] [DecidableEq V] [Fintype E] (G : LGraph V E)

omit [DecidableEq E] in
theorem request_size (hn : Fintype.card (E ⊕ E) ≤ N) (S : Finset E) :
    Fintype.card (↥S ⊕ ↥S) ≤ N := by
  rw [Fintype.card_sum] at hn
  rw [Fintype.card_sum,Fintype.card_coe]
  exact (Nat.add_le_add (Finset.card_le_univ S) (Finset.card_le_univ S)).trans hn

def subgraph (G : LGraph V E) (S : Finset E) := G.restrict (Function.Embedding.subtype (· ∈ S))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem subgraph_loopless (hg : G.Loopless) (S : Finset E) : (G.subgraph S).Loopless :=
  fun i => hg i.val

/-- Transfer any dominating split back from the restricted edge type. -/
def liftSplit (S : Finset E) (a : E → ℤ) (Z : Finset (↥S ⊕ ↥S))
    (hd : Disjoint Z.toLeft Z.toRight)
    (hopt : ∀ J, (G.subgraph S).Packing (k/2 + (k-k/2)) J →
      (∑ e ∈ J, a e.val) ≤ ∑ e ∈ Z.toLeft ∪ Z.toRight, a e.val) :
    G.SplitAnswer S k a := by
  let f := Function.Embedding.subtype (· ∈ S)
  refine ⟨Z.toLeft.map f, Z.toRight.map f, (Finset.disjoint_map f).mpr hd, ?_, ?_⟩
  · rw [← Finset.map_union]
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact i.property
  · intro I hi hp
    obtain ⟨J,hj,h⟩ := G.packing_lift hi hp
    have hp' : (G.subgraph S).Packing (k/2 + (k-k/2)) J := by
      rw [show k/2 + (k-k/2) = k by omega]
      exact hj
    rw [← Finset.map_union, ← h, Finset.sum_map, Finset.sum_map]
    exact hopt J hp'

noncomputable def request (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
    (S : Finset E) (hk : 2 ≤ k) (a : E → ℤ) (τ : RequestTape S k N b A) :
    G.SplitAnswer S k a := by
  let D := G.subgraph S
  let p (i : ↥S) := a i.val
  have hl : 0 < k / 2 := by omega
  have hr : 0 < k - k / 2 := by omega
  exact G.liftSplit S a _
    (D.splitRun_disjoint (G.subgraph_loopless hg S) (request_size hn S) hl hr p τ)
    (D.splitRun_dominates (G.subgraph_loopless hg S) (request_size hn S) hl hr p τ)

theorem request_failures (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
    (S : Finset E) (hk : 2 ≤ k) (hN : 0 < N) (a : E → ℤ) (ha : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    Risk (N ^ b) 1 (fun τ : RequestTape S k N b A => ¬ (G.request hg hn S hk a τ).Legal) := by
  classical
  let f := Function.Embedding.subtype (· ∈ S)
  let D := G.subgraph S
  have hl : 0 < k / 2 := by omega
  have hr : 0 < k - k / 2 := by omega
  have h : Risk (N ^ b) 1 (fun τ : RequestTape S k N b A =>
      ¬ ScaledSplit.Legal D (k / 2) (k-k/2)
        (D.splitRun (G.subgraph_loopless hg S) (request_size hn S) hl hr (a ∘ f) b A τ)) := by
    apply Risk.iff_count.mpr
    rw [one_mul]
    exact D.splitRun_failures (G.subgraph_loopless hg S) (request_size hn S)
      hl hr (a ∘ f) hN (fun e => ha e.val) b
  apply h.mono
  intro τ hbad hgood
  exact hbad ⟨Packing.map (f := f) hgood.2.1, Packing.map (f := f) hgood.2.2⟩

end GraphicMI.LGraph
