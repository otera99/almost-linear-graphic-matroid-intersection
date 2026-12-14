module

public import GraphicMI.Ram.ArborMiddle

/-! Search proceeds only if the current maximum-packing query accepted. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

variable {m n k w N b T R f ask scan : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    {a : Slots} {x : PackTrial.Addr} {ω σ : Bits} {Z : Option (Boundary G)}
    {t l r j q : ℕ} (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost)

def Recursive (G : LGraph (Fin n) (Fin m)) (p : Program) (f w N b R : ℕ)
    (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost) (T : ℕ)
    (a : Slots) (Z : Option (Boundary G)) (t : ℕ) :=
  ∀ {l r j q : ℕ} {x : PackTrial.Addr} {σ : Bits},
    l ≤ r → r ≤ m → r-l ≤ 2^t → j+2*(t+2) ≤ (N+2)^1 → x.base ≤ frontier N R j →
    (go Q t l r).read σ = some (q,Z) →
    Call w p f (vs x a m N b (vertices G) l r) σ q
      (fare Q bill t l r σ + duration m T t) (startAt G x a w)
      (fits w N R x.base (j+2*(t+2))) (ArborTrial.endAt G x a w Z)

def chooseBranch (f : ℕ) :=
  Stmt.cond (.bin .eq (.reg 17) (.reg 0))
    (returning 18 f (Arg.next (.reg 14) Arg.mid))
    (returning 18 f (Arg.next Arg.mid (.reg 15)))

def continueBody (scan f : ℕ) :=
  Stmt.seq (.call 17 scan Arg.full) (chooseBranch f)

set_option maxHeartbeats 1400000 in
theorem recurse (ih : Recursive G p f w N b R Q bill T a Z t)
    (ha : Bounds m n w a) (h : l+1 < r) (hr : r ≤ m) (hg : r-l ≤ 2^(t+1))
    (hj : j+2*(t+1+2) ≤ (N+2)^1) {y : ℕ} (hy : y ≤ frontier N R (j+2))
    (Y : G.Packed ((l+r)/2))
    (hread : (if Y.labels.card=m then go Q t l ((l+r)/2) else go Q t ((l+r)/2) r).read
        σ = some (q,Z))
    {st v u : State} {hf : Heap}
    (hst : WordsOk w u) (ho : Owned w hf (startAt G (restart x y) a w) u)
    (hσ : skipBits u.pos ω = σ)
    (h₀ : st.regs = argRegs (vs x a m N b (vertices G) l r))
    (h₁ : v.regs = Function.update st.regs 16 y)
    (h₂ : u.regs = Function.update v.regs 17 (ColorPath.find Y.blocks m)) :
    ∃ z, ∃ i last : ℕ, Runs w p ω (chooseBranch f) u (.returned last) z (3+i+1) ∧
      (i:ℝ≥0∞) ≤ (if Y.labels.card=m then fare Q bill t l ((l+r)/2)
        else fare Q bill t ((l+r)/2) r) σ + ((duration m T t+80:ℕ):ℝ≥0∞) ∧
      z.pos = u.pos+q ∧ fits w N R y (j+2*(t+1+2)) last ∧
      Owned w hf (ArborTrial.endAt G x a w Z last) z := by
  obtain ⟨hleft,hright,he⟩ := eval_next ha (by omega : l ≤ r) hr h₀ h₁ h₂
  simp only [found_all] at he
  rw [pow_succ] at hg
  have hk : j+2+2*(t+2) = j+2*(t+1+2) := by omega
  by_cases hc : Y.labels.card=m
  · rw [ite_eq_left hc] at he hread ⊢
    obtain ⟨z,i,last,run,time,pos,fit,out⟩ :=
      return_call (ih (l := l) (r := (l+r)/2) (j := j+2) (x := restart x y)
        (by omega) (by omega) (by omega) (by omega) hy hread) 18 hst hleft ho hσ
    rw [hk] at fit
    exact ⟨z,i,last,runs_cond_iff.mpr ⟨1,i,he,run,rfl⟩,
      ret_bound time (by decide),pos,fit,out⟩
  · rw [ite_eq_right hc] at he hread ⊢
    obtain ⟨z,i,last,run,time,pos,fit,out⟩ :=
      return_call (ih (l := (l+r)/2) (r := r) (j := j+2) (x := restart x y)
        (by omega) hr (by omega) (by omega) hy hread) 18 hst hright ho hσ
    rw [hk] at fit
    exact ⟨z,i,last,runs_cond_iff.mpr ⟨0,i,he,run,rfl⟩,
      ret_bound time (by decide),pos,fit,out⟩

set_option maxHeartbeats 2000000 in
theorem mid_body (ih : Recursive G p f w N b R Q bill T a Z t)
    (hq : ∀ k ≤ m, Query G p ask w N b R k (Q k) (bill k) T)
    (good : Good Q) (hp : p.procs[scan]? = some ColorPath.scan)
    (ha : Bounds m n w a) (h : l+1 < r) (hr : r ≤ m) (hg : r-l ≤ 2^(t+1))
    (hj : j+2*(t+1+2) ≤ (N+2)^1) (hx : x.base ≤ frontier N R j)
    (hread : (go Q (t+1) l r).read σ = some (q,Z)) :
    Body w p (nextBody ask scan f) (vs x a m N b (vertices G) l r) σ q
      (fare Q bill (t+1) l r σ + midTime m T t) (startAt G x a w)
      (fits w N R x.base (j+2*(t+1+2))) (ArborTrial.endAt G x a w Z) := by
  intro st hf ω hst h₀ ho hσ
  obtain ⟨u,Y,hY,hnext⟩ := (go_iff Q good hr h).mp hread
  have hv := eval_mid ha (by omega : l ≤ r) hr h₀
  have ho' : Owned w hf (startAt G x a w * 1) st := by rwa [mul_one]
  obtain ⟨v,i,y,hw,h₁,ht,hcost,⟨hstart,hfit,hy⟩,hpost,hrun⟩ :=
    stage (reg := 16) (slot := 5) (hq _ (by omega : (l+r)/2 ≤ m))
      (by omega : j+2 ≤ (N+2)^1) hx ha.flags hY hσ hst hv ho'
      (by rw [h₀]; rfl) (by decide) (continueBody scan f)
  rw [mul_one] at hpost
  cases Y with
  | none =>
    obtain ⟨rfl,rfl⟩ := hnext
    have hstop := none_done (drop hpost (Flat.list _ _))
    have hret : Runs w p ω (.ret (.reg 16)) v (.returned y) v 2 :=
      ret_last (by rw [h₁,Function.update_self])
    exact ⟨v,_,y,hrun hret,(mid_reject hcost).trans (add_le_add_left (fare_le Q bill t h σ) _),
      ht,⟨by omega,hfit,hy.trans (frontier_le (by omega))⟩,hstop⟩
  | some Y =>
    obtain ⟨q',rfl,hread'⟩ := hnext
    rw [fare_succ Q bill t good hr h hY]
    have hσ₁ : skipBits v.pos ω = skipBits u σ := by rw [ht,←Fresh.offset_add,hσ]
    rw [mul_comm] at hpost
    have harg := eval_scan h₀ h₁ (by omega : x.base+1 < 2^w)
    obtain ⟨s,k,z,hscan,hk,hs,h₂,hz,hout⟩ :=
      Call.frame (scan_call Y hp (by have := ha.small; omega : 1 < 2^w)
        (x.base+1) (skipBits u σ)) (Flat.list _ _) _
        17 hw harg hpost hσ₁
    subst z
    rw [mul_comm] at hout
    have hσ₂ : skipBits s.pos ω = skipBits u σ := by rw [hs,Nat.add_zero,hσ₁]
    obtain ⟨z,j',last,hre,hj',hz,⟨hlo,hhi,hmax⟩,hfinal⟩ :=
      recurse Q bill ih ha h hr hg hj hy Y hread' (hscan.wordsOk hw).1
        (drop hout (Flat.list _ _)) hσ₂ h₀ h₁ h₂
    have hjoin : Runs w p ω (continueBody scan f) v (.returned last) z (k+(3+j'+1)+1) :=
      runs_seq_iff.mpr (.inr ⟨_,_,_,hscan,hre,rfl⟩)
    have hk' : k ≤ 30*m+20+1+argsSize Arg.full := by exact_mod_cast hk
    have ha' : argsSize Arg.full ≤ 20 := by decide
    refine ⟨z,_,last,hrun hjoin,mid_charge hcost hj' (by omega),
      by rw [hz,hs,ht,Nat.add_zero,Nat.add_assoc],⟨by omega,hhi,hmax⟩,hfinal⟩

end GraphicMI.Ram.ArborTrial
