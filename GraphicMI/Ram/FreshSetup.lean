module

public import GraphicMI.Ram.FreshRoots

/-!
# Fresh requests and the actual sampler in the setup procedure

The choice of valid roots in the logical request can be made once per
local graph. The caller can use the actual representative column in
memory. Setup gives exactly the tape, bit offset and sampling bill used
in the tree, with the local labels read in RAM order.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM CentroidRoots LGraph

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {V E : Type*} {G : LGraph V E} {N n m k l b d w A u : ℕ}

theorem Local.hasSource (D : Local G N) (I : Finset (Fin D.m)) :
    Nonempty (CentroidRoots.Source (Child.graph D.graph I) N) := by
  obtain ⟨S,t,hS,_⟩ := CentroidRoots.runs (Child.graph D.graph I) le_rfl (fun _ => false)
  have hi : I.card ≤ D.m := I.card_le_univ.trans_eq (by simp)
  have := D.span
  exact ⟨S,hS,Child.no_loops _ _ D.source.loopless,Child.compact _ _,by simp; omega⟩

noncomputable def fixed (G : LGraph V E) (N b A : ℕ) : Choose Unit G N b A :=
  fun _ D _ _ _ I => ((),Classical.choice (D.hasSource I))

theorem Local.result_eq (D : Local G N) (p : Program) (c : ℕ) (hk : 2 ≤ k) (hu : k ≤ N)
    (a : E → ℤ) (τ : Tape b A (D.ticket hk hu))
    (R : CentroidRoots.Source D.graph N) :
    D.result p c hk hu a τ =
      R.splitRun p c (by omega : 0 < k/2) (by omega : 0 < k-k/2) D.size (a ∘ D.ix) b A τ := by
  unfold Local.result CentroidRoots.Source.splitRun
  rw [D.source.splitPlan_eq R]

namespace Settings
open TrialSetup TrialDraw Sampling

variable (s : Settings N b d w) {p : Program} (hp : p.HasAt u (block u))
    (a : Fin n → ℤ) (id : Fin m → Fin n) (flip : Bool) (X Y : Finset (Fin m)) (v : Ptr)
    (ha : ∀ j, (a j).natAbs ≤ N^d) (hv : v.Valid m w)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)

include hp ha hv

theorem pair_works (A : ℕ) :
    let q := pairTicket m hk hl uk ul
    Works w p u v m N (perturbRange N b) flip (scaledAlphabet k l N) m
      (rounds N b A) (pairTime m) (s.sampler A q)
      (fun τ => values τ.1 ++ values τ.2) (s.bill A q)
      (pairInput a id X Y v) (fun τ => pairResult a id flip X Y v N τ.1) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  exact TrialSetup.pair_works (K := scaledAlphabet k l N) hp a id flip X Y v A s.big ha s.word hv s.perturb
    (s.alphabet (pairTicket m hk hl uk ul))

theorem split_works (A : ℕ) :
    let q : Query N := ⟨.split m,k,l,hk,hl,uk,ul⟩
    Works w p (u+1) v m N (perturbRange N b) flip (scaledAlphabet k l N) (m+m)
      (rounds N b A) (splitTime m) (s.sampler A q)
      (fun τ => values (τ.1 ∘ splitOrder m) ++ values τ.2) (s.bill A q)
      (splitInput a id X v) (fun τ => splitResult a id flip X v N τ.1) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  exact TrialSetup.split_works (K := scaledAlphabet k l N) hp a id flip X v A s.big ha s.word hv s.perturb
    (s.alphabet ⟨.split m,k,l,hk,hl,uk,ul⟩)

end Settings
end GraphicMI.Ram.Fresh
