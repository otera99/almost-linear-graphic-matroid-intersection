module

public import GraphicMI.Ram.ArborMainFrame
public import GraphicMI.Ram.ArborLoop

/-! Compose compact initialization with the full adaptive search. Each
retry has its own arena. The input columns survive all outcomes. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

set_option maxHeartbeats 1700000
variable {m n w N R f b T initP loopP : ℕ} {p : Program}
    (G : LGraph (Fin n) (Fin m)) {Q : ∀ k, Attempt (G.Packed k)} {bill : ℕ → Cost}
    (hp : p.procs[f]? = some (mainBody initP loopP))
    (hi : p.HasAt initP (initCode initP)) (hloop : Loop G p loopP w N b R Q bill T)
    (hR : 8 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ w) (hm : 2*m ≤ N) (hN : 8 ≤ N)

include hp hi hloop hR hw hm hN

theorem main_call {j q : ℕ} {σ : Bits} {Z : Option (Boundary G)} {x : PackTrial.Addr}
    (hj : j+stride m ≤ (N+2)^1) (hx : x.base ≤ frontier N R j)
    (hr : (go Q (Nat.clog 2 m) 0 m).read σ = some (q,Z)) :
    Call w p f (args x m N b) σ q
      (fare Q bill (Nat.clog 2 m) 0 m σ +
        ((initTime m + duration m T (Nat.clog 2 m) + 1000 : ℕ) : ℝ≥0∞))
      (PackTrial.before G (fun _ => 1) x w)
      (fun y => x.base < y ∧ y < 2^w ∧ y ≤ frontier N R (j+stride m))
      (after G x w Z) := by
  apply Fresh.Driver.call hp
  intro st hf ω hword hregs ho hσ
  obtain ⟨hb,hfr,hboot,hc⟩ := main_room (n := n) hR hw hm hN hj hx
  let a := locate x.base m
  let x' := restart x (advance m x.base)
  let temp := {st with regs := Function.update st.regs 9 (vertices G)}
  have he := (main_eval G (z := temp) hb hc hregs rfl).1
  rw [main_alloc G hb] at ho
  obtain ⟨u,r,y,h₁,ht₁,hpos₁,hreg₁,hy,hpost₁⟩ :=
    Call.frame (init_call G x.s x.t a.x hi (by omega : 7 < 2^w) hboot (σ := σ))
      (Flat.mul (Flat.mul (Flat.list _ _) (Flat.list _ _)) (Flat.free _ _)) _
      9 hword he ho hσ
  subst y
  change Owned w hf (initPost G x.s x.t a.x * savedInput x m w) u at hpost₁
  rw [main_ready G] at hpost₁
  have he' := (main_eval G hb hc hregs hreg₁).2
  have hs : skipBits u.pos ω = σ := by rw [hpos₁,Nat.add_zero,hσ]
  have hj' : j+2+2*(Nat.clog 2 m+2) = j+stride m := by unfold stride; omega
  obtain ⟨z,s,last,h₂,ht₂,hpos₂,hreg₂,⟨hlo,hhi,hend⟩,hpost₂⟩ :=
    hloop (j := j+2) (x := x') hb (by rwa [hj']) hfr hr 10 (h₁.wordsOk hword).1 he' hpost₁ hs
  have hret : Runs w p ω (.ret (.reg 10)) z (.returned last) z 2 :=
    ret_last (by simp [hreg₂])
  have hrun : Runs w p ω (mainBody initP loopP) st (.returned last) z (r+(s+2+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,hret,rfl⟩),rfl⟩)
  rw [hj'] at hend
  refine ⟨z,_,last,hrun,main_time ht₁ ht₂,?_,⟨?_,hhi,hend⟩,?_⟩
  · rw [hpos₂,hpos₁,Nat.add_zero]
  · dsimp only [x',restart,advance,locate] at hlo
    omega
  · rw [← main_after]
    exact hpost₂

theorem main_meets :
    Trial G p f w N b R (go Q (Nat.clog 2 m) 0 m)
      (fare Q bill (Nat.clog 2 m) 0 m) (initTime m + duration m T (Nat.clog 2 m) + 1000) := by
  intro j x st hf as' q ω Z reg hj hx hword he ho hr
  obtain ⟨z,t,last,hrun,ht,hpos,hreg,⟨hl,hh,hfr⟩,hpost⟩ :=
    main_call G hp hi hloop hR hw hm hN hj hx hr reg hword he ho rfl
  exact ⟨z,t,last,hrun,by rwa [Nat.cast_add,← add_assoc],hpos,hreg,hl,hh,hfr,hpost⟩

end GraphicMI.Ram.ArborTrial
