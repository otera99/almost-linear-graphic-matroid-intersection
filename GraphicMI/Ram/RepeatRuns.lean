module

public import GraphicMI.Ram.RepeatCore
import Mathlib.Tactic.Linarith

/-! The cost of the actual restart loop is dominated on each terminating
prefix by the adaptive block cost. In particular a block clear is charged
exactly once per complete block of rejected reads. -/

@[expose] public section
namespace GraphicMI.Ram.Repeat

open WordRAM WordRAM.Sep Sampling
open scoped ENNReal

variable {β : Type*} {xs : List ℕ} {encode : β → List ℕ} {len : Expr}
  {W N D stride T f i q : ℕ} {p : Program} {trial : Stmt} {A : Attempt β} {c : Cost}
  {ω : Bits} {st : State} {x : β}

structure Room (xs : List ℕ) (W N D stride : ℕ) : Prop where
  width : xs.length < 2^W
  fit : xs.length ≤ frontier N D 1
  words : ∀ x ∈ xs, x < 2^W
  count : block D < 2^W
  slots : 1 + block D * stride ≤ (N+2)^1

noncomputable def charge (N D : ℕ) : ℝ≥0∞ := ((N : ℝ≥0∞)+2)^degree D

noncomputable def due (xs : List ℕ) (len : Expr) (T : ℕ) (c : Cost) (ω : Bits) : ℝ≥0∞ :=
  ((T+overhead xs len : ℕ):ℝ≥0∞) + c ω

noncomputable def partialCost (xs : List ℕ) (len : Expr) (T N D : ℕ)
    (A : Attempt β) (c : Cost) (ω : Bits) (i : ℕ) :=
    (∑ j ∈ Finset.range i, due xs len T c ((A.rest^[j]) ω)) +
      (↑(i/block D) : ℝ≥0∞) * charge N D

theorem partial_succ :
    partialCost xs len T N D A c ω (i+1) =
      partialCost xs len T N D A c ω i + due xs len T c ((A.rest^[i]) ω) +
      (clears D i : ℝ≥0∞) * charge N D := by
  have hd : (i+1)/block D = i/block D + clears D i := by
    apply Eq.symm
    exact Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_succ _))
  unfold partialCost
  rw [Finset.sum_range_succ,hd,Nat.cast_add,add_mul]
  ac_rfl

private theorem cost_le {t k r : ℕ} {B X Y : ℝ≥0∞}
    (ht : (t : ℝ≥0∞) ≤ B) (hk : (k : ℝ≥0∞) ≤ T + X)
    (hr : (r : ℝ≥0∞) + 14 ≤ overhead xs len + Y) :
    ((t+k+r+14 : ℕ):ℝ≥0∞) ≤ B + (((T+overhead xs len : ℕ):ℝ≥0∞) + X) + Y := by
  push_cast
  rw [add_assoc _ (r : ℝ≥0∞)]
  exact (add_le_add (add_le_add ht hk) hr).trans_eq (by ac_rfl)

private theorem paid_clear {r : ℕ} (h : r ≤ 20 + clears D i * (N+2)^degree D) :
    (r:ℝ≥0∞) + 14 ≤ overhead xs len + (clears D i : ℝ≥0∞) * charge N D := by
  unfold charge
  exact_mod_cast (show r+14 ≤ overhead xs len + clears D i * (N+2)^degree D by
    unfold overhead; omega)

def Resume (W : ℕ) (p : Program) (ω : Bits) (s : Stmt) (st u : State) (t : ℕ) :=
  ∀ {l z r}, Runs W p ω s u (.returned l) z r → Runs W p ω s st (.returned l) z (t+r)

theorem prefix_runs (hp : Step xs encode len W N D stride T p trial A c)
    (h : Room xs W N D stride)
    (h₀ : Input xs W N D 1 st) (h₁ : st.regs 2 = block D) (h₂ : st.pos = 0)
    (hj : ω ∈ A.pending i) (f : ℕ) :
    ∃ u t, Resume W p ω (loop D f trial len) st u t ∧
      (t:ℝ≥0∞) ≤ partialCost xs len T N D A c ω i ∧
      Input xs W N D (slot D stride i) u ∧ u.regs 2 = block D - i%block D ∧
      skipBits u.pos ω = (A.rest^[i]) ω := by
  have hw := (block_gt D).trans h.count
  induction i with
  | zero =>
    exact ⟨st,0,fun {_ _ _} hr => by simpa,by simp [partialCost],by simpa [slot],
      by simpa,by ext; simp [skipBits,h₂]⟩
  | succ i ih =>
    rw [A.pending_succ] at hj
    obtain ⟨u,t,hu,ht,hinput,hreg,hσ⟩ := ih hj.2
    obtain ⟨q,hq⟩ := hj.1
    change A.read ((A.rest^[i]) ω) = some (q,none) at hq
    have hs := slot_le (i := i) h.slots
    obtain ⟨v,k,last,hr,hk,hpos,hv,hlo,hhi,hfit,hmem,hzero,hflag⟩ :=
      hp hs hinput (ω := ω) (q := q) (result := none) (by rwa [hσ])
    change v.mem (v.regs 1) = 0 at hflag
    have hlast : v.regs 3 = last := by simp [hv]
    obtain ⟨z,r,ha,hcost,hz,hin,hleft⟩ := advance_runs (p := p) (ω := ω) (i := i)
      h.count h.fit h.slots (hr.wordsOk hinput.words).1 (by simp [hv,hinput.length])
      (by simp [hv,hreg]) (hlast.symm ▸ hinput.base.trans hlo) (by rwa [hlast]) hmem
      (by rwa [hlast])
    have hb : Runs W p ω (body D f trial len) u .normal z (k+(2+r+1)+1) := by
      exact runs_seq_iff.mpr (.inr ⟨v,k,_,hr,runs_cond_iff.mpr ⟨0,r,
        by simp [Expr.eval,hflag],ha,rfl⟩,rfl⟩)
    refine ⟨z,t+k+r+6,?_,?_,hin,hleft,?_⟩
    · intro l y s hy
      rw [show t+k+r+6+s = t+(1+(k+(2+r+1)+1)+s+1) by omega]
      exact hu (runs_loop_iff.mpr (.inr (.inr ⟨1,z,_,s,by simp [Expr.eval,hw],
        by decide,hb,hy,rfl⟩)))
    · rw [partial_succ,due]
      rw [hσ] at hk
      exact le_trans (Nat.cast_le.mpr (by omega)) (cost_le ht hk (paid_clear hcost))
    · rw [hz,hpos,Function.iterate_succ_apply',A.rest_of_failure hq,← hσ]
      funext a
      simp [skipBits,Nat.add_assoc]

theorem body_runs (hp : Step xs encode len W N D stride T p trial A c)
    (h : Room xs W N D stride) (hcopy : p.HasAt f [copyWords])
    (hj : ω ∈ A.pending i)
    (hq : A.read ((A.rest^[i]) ω) = some (q,some x)) :
    ∃ z t, Runs W p ω (entry D f trial len) (startState [xs.length] (initMem xs) 0)
      (.returned (encode x).length) z t ∧ ListAt z.mem 0 (encode x) ∧
      ((t+2 : ℕ) : ℝ≥0∞) ≤ A.block (block D) (charge N D) (due xs len T c) ω := by
  have hw := (block_gt D).trans h.count
  obtain ⟨st,hinit,h₀,h₁,h₂⟩ := init_runs (p := p) (ω := ω) h.width h.fit h.words h.count
  obtain ⟨u,t,hu,ht,hinput,_,hσ⟩ := prefix_runs hp h h₀ h₁ h₂ hj f
  obtain ⟨v,k,_,hr,hk,_,hv,_,_,_,_,_,hpost⟩ :=
    hp (slot_le h.slots) hinput (ω := ω) (q := q) (result := some x) (by rwa [hσ])
  change Finish xs (encode x) len W v at hpost
  obtain ⟨z,r,ha,hcost,hout⟩ := finish_runs (ω := ω) hcopy hw
    (by simpa [hv] using hinput.base) hpost
  have hb : Runs W p ω (body D f trial len) u (.returned (encode x).length) z
      (k+(2+r+1)+1) := by
    exact runs_seq_iff.mpr (.inr ⟨v,k,_,hr,runs_cond_iff.mpr ⟨v.mem (v.regs 1),r,
      by simp [Expr.eval],by rw [ite_eq_right hpost.flag]; exact ha,rfl⟩,rfl⟩)
  have hl := hu (r := 1+(k+(2+r+1)+1)+1) (runs_loop_iff.mpr (.inr (.inl
    ⟨1,_,_,by simp [Expr.eval,hw],by decide,hb,rfl,rfl⟩)))
  refine ⟨z,_,runs_seq_iff.mpr (.inr ⟨_,_,_,hinit,hl,rfl⟩),hout,?_⟩
  have hs : (A.rest^[i]) ω ∉ A.failed := by
    rintro ⟨q',hq'⟩
    rw [hq] at hq'
    cases hq'
  rw [A.block_eq hj hs (show 0 < block D from Nat.succ_pos _),Finset.sum_range_succ,
    add_right_comm _ _ ((↑(i/block D) : ℝ≥0∞) * charge N D)]
  rw [hσ] at hk
  have hpaid : (r : ℝ≥0∞)+14 ≤ overhead xs len + (0 : ℝ≥0∞) := by
    exact_mod_cast (show r+14 ≤ overhead xs len + 0 by unfold overhead; omega)
  have hle := cost_le ht hk hpaid
  rw [add_zero] at hle
  refine le_trans ?_ hle
  exact Nat.cast_le.mpr (by omega)

theorem runsTo (hp : Step xs encode len W N D stride T p trial A c)
    (h : Room xs W N D stride) (hcopy : p.HasAt f [copyWords])
    (he : p.procs[0]? = some (entry D f trial len)) (hj : ω ∈ A.pending i)
    (hq : A.read ((A.rest^[i]) ω) = some (q,some x)) :
    ∃ t, RunsTo W p xs ω (encode x) t ∧
      (t : ℝ≥0∞) ≤ A.block (block D) (charge N D) (due xs len T c) ω := by
  obtain ⟨_,_,hr,hout,hbound⟩ := body_runs hp h hcopy hj hq
  exact ⟨_,runsTo_of_entry he h.width hr rfl hout,hbound⟩

end GraphicMI.Ram.Repeat
