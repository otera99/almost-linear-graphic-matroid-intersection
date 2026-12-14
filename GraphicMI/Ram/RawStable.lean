module

public import GraphicMI.Ram.RawBody
public import GraphicMI.Ram.FreshRoots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two uniform choices, independent of the address or the contents
of the caller frame. Valid representative tables yield the same trial,
and the same upper time bound works for all such tables. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM TrialSetup TrialDraw CentroidRoots Normalize Sampling

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

variable {m n r N b A W : ℕ}

theorem source (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))
    (hl : (Child.graph G S).Loopless) (hm : m ≤ N) : Nonempty (Src G S N) := by
  obtain ⟨s,_,hs,_⟩ := CentroidRoots.runs (Child.graph G S) (le_refl 2) (fun _ => false)
  have h : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  exact ⟨s,hs,hl,Child.compact G S,by simpa using h.trans hm⟩

theorem stable {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (a : Fin m → ℤ) (X X' : CentroidRoots.Source G N) (Y Y' : CentroidRoots.Source H N)
    (p : Program) (cw b A : ℕ) :
    PriceOrder.ordinary a X Y p cw b A = PriceOrder.ordinary a X' Y' p cw b A := by
  have he : X.ordinary Y = X'.ordinary Y' := by
    funext w T U ht hu
    unfold CentroidRoots.Source.ordinary
    rw [X.stage_eq X',Y.stage_eq Y']
  unfold PriceOrder.ordinary
  rw [he]

theorem estimates (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)
    (X : Src G (live G H) N) (Y : Src H (live G H) N)
    (p : Program) (cw : ℕ) (hN : 2 ≤ N) (hb : 0 < b) (ha : ∀ i, (a i).natAbs ≤ A)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W) :
    let I := live G H
    let L := ordinarySampler (Equiv.refl (Fin I.card)) hr A hc
    let bill := arrays (Equiv.refl (Fin I.card)) hr hc (classBudget_pos _) (ordinaryCount N b A)
    let solve := PriceOrder.ordinary (a ∘ Restrict.index I) X Y p cw b A
    Estimate (Attempt.fixed L (fun τ => (solve τ).map (restore G H a))) (Certified.Valid G H a)
      bill (I.card+1+(ordinaryCount N b A+1)) (N^b) := by
  intro I L bill solve
  have hM := hN.trans (Nat.le_pow hb)
  have hg := PriceOrder.guarantee (a ∘ Restrict.index I) (fun i => ha _) X Y p cw hN hb
  exact (TrialDraw.ordinary (Equiv.refl (Fin I.card)) hr A hc).estimate
    (hg.attach hM (fun _ => restore G H a) (fun _ _ _ h => restore_valid G H a h)) hM

theorem uniform_time {B K : ℝ} {s : ℕ} (hK : 1 ≤ K) (hs : K * (s : ℝ) ≤ B) :
    ∃ t : ℕ, K * ((t+s : ℕ) : ℝ) ≤ B ∧
      ∀ u : ℕ, K * ((u+s : ℕ) : ℝ) ≤ B → u ≤ t := by
  obtain ⟨M,hM⟩ := exists_nat_gt B
  let good : ℕ → Prop := fun u => K * ((u+s : ℕ) : ℝ) ≤ B
  classical
  have h0 : good 0 := by simpa [good] using hs
  refine ⟨Nat.findGreatest good M,Nat.findGreatest_spec (Nat.zero_le M) h0,?_⟩
  intro u hu
  have he : (u : ℝ) ≤ B := by
    calc
      _ ≤ ((u+s : ℕ) : ℝ) := by simp
      _ ≤ K * ((u+s : ℕ) : ℝ) := le_mul_of_one_le_left (by positivity) hK
      _ ≤ _ := hu
  exact Nat.le_findGreatest (by exact_mod_cast (he.trans hM.le)) hu

end GraphicMI.Ram.Raw
