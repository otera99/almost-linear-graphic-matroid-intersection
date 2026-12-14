module

public import GraphicMI.Ram.ProjectPolicy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both update costs and the extra instructions fit inside the existing
charge for each network. The estimates do not assume a nonempty input. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM CentroidRoots LGraph Reduction FlowDriver MinCostFlow

variable {n r m N f w c D k l o g u v t : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {T U : Finset (Fin m)} {Q : Program} {I : Instance}
    {out : List ℕ}

theorem room (hm : m ≤ N) (hw : (scale D+1)*Ram.bits N ≤ w) :
    Room N m w ∧ N < 2^w ∧ 1 + (m + (m + cells (2*m) N)) < 2^w := by
  have hd : 100*((N+2)+2)^2 < 2^w := by
    have hp : (N+2) ≤ (N+2)^(D+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N+2) (by omega : 1 ≤ D+1)
    have h := (scale_bound N D).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (show 0 < Ram.bits N from Nat.succ_pos _)).trans_le hw))
    exact lt_of_le_of_lt (by gcongr) h
  have hl : levels N ≤ 12 * (N+3) :=
    (depth_bound N).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_le_self _ _)))
  have hc : cells (2*m) N ≤ 12*(N+3)*(2*N) :=
    Nat.mul_le_mul hl (Nat.mul_le_mul_left 2 hm)
  have ha : 15+2*(12*(N+3))+1+(N+(N+12*(N+3)*(2*N))) < 2^w := by nlinarith
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem side_fits (L : Side G T N) (hm : m ≤ N) (hw : (scale D+1)*Ram.bits N ≤ w) :
    sideSize m L.o L.g < 2^w ∧ levels N * L.o < 2^w := by
  have h := room hm hw
  have ho : T.card ≤ m := by simpa using T.card_le_univ
  have hg : L.g ≤ levels N * T.card := L.gate_count
  have hm' := Nat.mul_le_mul_left (levels N) ho
  have he : cells (2*m) N = levels N * m + levels N * m := by
    change levels N * (2*m) = _
    rw [two_mul,Nat.mul_add]
  rw [sideSize,L.output_count]
  omega

theorem one_cost (hh : Hosted Q c D N [] I out t) (hs : m+o+g+1 ≤ localSize I)
    (hw : 4000 ≤ Ram.bits N) (hk : k ≤ N) :
    time m o g k ≤ 4*t := by
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have hr : reserve I N ≤ t := (Nat.le_add_left _ _).trans ht
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+2)
  have hc : Nat.clog 2 k ≤ Ram.bits N := Nat.clog_le_of_le_pow (by unfold Ram.bits; omega)
  have hl : 6600*(Nat.clog 2 k+1) ≤ 4*(Ram.bits N)^2 := by
    nlinarith [Nat.mul_le_mul_right (Ram.bits N) hw]
  calc
    _ ≤ _ := time_le m o g k
    _ = 6600*(Nat.clog 2 k+1)*(m+o+g+1) := by ring
    _ ≤ 4*(Ram.bits N)^2*localSize I := Nat.mul_le_mul hl hs
    _ = 4*reserve I N := by unfold reserve; ring
    _ ≤ 4*t := Nat.mul_le_mul_left _ hr

theorem cost (hh : Hosted Q c D N [] I out t) (hs : sideSize m o g + sideSize m u v ≤ I.n)
    (hw : 4000 ≤ Ram.bits N) (hk : k ≤ N) (hl : l ≤ N) :
    900*(1001*t/1001) + total m o g u v k l + 200 ≤ 910*(1001*t/1001) := by
  unfold sideSize at hs
  have h₁ := one_cost (m := m) (o := o) (g := g) hh (by unfold localSize; omega) hw hk
  have h₂ := one_cost (m := m) (o := u) (g := v) hh (by unfold localSize; omega) hw hl
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have hr : reserve I N ≤ t := (Nat.le_add_left _ _).trans ht
  have ht' : 4000^2 ≤ t := by
    refine le_trans ?_ hr
    exact (Nat.pow_le_pow_left hw 2).trans (Nat.le_mul_of_pos_left _ (by unfold localSize; omega))
  unfold total
  omega

end GraphicMI.Ram.Project
