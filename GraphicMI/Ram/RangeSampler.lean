module

public import GraphicMI.RangeSampler
public import WordRAM.Prob
import WordRAM.Exec

/-!
# Exact sequential integer sampling on the word RAM

The two input registers hold the bound n and a power of two covering n.
The output register is the only register modified. All words count
towards the coin position, including the words rejected by the loop.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM RangeSampler MeasureTheory
open scoped ENNReal

def rangeLoop (bound modulus dst : ℕ) : Stmt :=
  .loop (.bin .eq (.bin .lt (.reg dst) (.reg bound)) (.const 0))
    (.seq (.rand dst) (.assign dst (.bin .mod (.reg dst) (.reg modulus))))

def sampleRange (bound modulus dst : ℕ) : Stmt :=
  .seq (.assign dst (.reg bound)) (rangeLoop bound modulus dst)

def deliver (st : State) (dst x q : ℕ) : State :=
  {st with regs := Function.update st.regs dst x, pos := st.pos + q}

variable {w r n bound modulus dst i : ℕ} {st : State} {ω : Bits} {p : Program} {x : Fin n}

private theorem rangeLoop_step (hw : 1 < 2 ^ w) (hr : r ≤ w)
    (hd : modulus ≠ dst) (hb : st.regs bound = n) (hm : st.regs modulus = 2^r)
    (hgo : n ≤ st.regs dst) {st' : State} {c : ℕ}
    (hcont : Runs w p ω (rangeLoop bound modulus dst)
      (deliver st dst (readWord ω st.pos r) w) .normal st' c) :
    Runs w p ω (rangeLoop bound modulus dst) st .normal st' (c+12) := by
  let u := deliver st dst (readWord ω st.pos w) w
  let v := deliver st dst (readWord ω st.pos r) w
  have h1 : Runs w p ω (.rand dst) st .normal u 1 :=
    runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩
  have h2 : Runs w p ω (.assign dst (.bin .mod (.reg dst) (.reg modulus))) u .normal v 4 := by
    refine runs_assign_iff.mpr ⟨readWord ω st.pos r, ?_, rfl, ?_, rfl⟩
    · have hfit := (readWord_lt ω st.pos r).trans_le (Nat.pow_le_pow_right (by decide) hr)
      simp [Expr.eval, u, deliver, hd, hm, BinOp.eval, readWord_mod ω st.pos hr, hfit]
    · simp [u, v, deliver]
  refine runs_loop_iff.mpr (.inr (.inr ⟨1, v, 6, c, ?_, by decide,
    runs_seq_iff.mpr (.inr ⟨u,1,4,h1,h2,rfl⟩), hcont, ?_⟩))
  · simp [Expr.eval, BinOp.eval, hb, not_lt.mpr hgo, hw]
  · change c+12 = 5+6+c+1
    omega

private theorem rangeLoop_stop (hw : 1 < 2 ^ w) (h : st.regs dst < st.regs bound) :
    Runs w p ω (rangeLoop bound modulus dst) st .normal st 6 := by
  exact runs_loop_iff.mpr (.inl ⟨by simp [Expr.eval, BinOp.eval, h, hw],rfl,rfl,rfl⟩)

private theorem shiftWord (q j : ℕ) :
    readWord (skipBits q ω) j r = readWord ω (q+j) r := (readWord_shift ω q j r).symm

private theorem candidate_shift (q j : ℕ) :
    candidate w r (skipBits q ω) (j+1) = candidate w r (skipBits (q+w) ω) j := by
  simp only [candidate, shiftWord, Nat.succ_mul]
  rw [Nat.add_comm (j*w), Nat.add_assoc]

private theorem rangeLoop_hit (hw : 1 < 2 ^ w) (hr : r ≤ w)
    (hd : modulus ≠ dst) (hd' : bound ≠ dst)
    (hb : st.regs bound = n) (hm : st.regs modulus = 2^r)
    (hgo : n ≤ st.regs dst)
    (h : skipBits st.pos ω ∈ hit w r n i x) :
    Runs w p ω (rangeLoop bound modulus dst) st .normal
      (deliver st dst x.val ((i+1)*w)) (12*(i+1)+6) := by
  induction i generalizing st with
  | zero =>
    have he : readWord ω st.pos r = x.val := by
      simpa only [Set.mem_ofPred_eq, candidate, shiftWord, Nat.zero_mul, Nat.add_zero] using h.2
    rw [Nat.zero_add, Nat.one_mul]
    apply rangeLoop_step hw hr hd hb hm hgo (c := 6)
    rw [he]
    apply rangeLoop_stop hw
    simpa only [deliver, Function.update_self, Function.update_of_ne hd', hb] using x.isLt
  | succ i ih =>
    let v := deliver st dst (readWord ω st.pos r) w
    have hv : n ≤ v.regs dst := by
      simpa only [v, deliver, Function.update_self, candidate, shiftWord,
        Nat.zero_mul, Nat.add_zero] using h.1 0 (Nat.succ_pos i)
    have hs : skipBits v.pos ω ∈ hit w r n i x := by
      constructor
      · intro j hj
        exact (candidate_shift (w := w) (r := r) (ω := ω) st.pos j) ▸
          h.1 (j+1) (Nat.succ_lt_succ hj)
      · exact (candidate_shift st.pos i).symm.trans h.2
    have hh := ih (by simp [v,deliver,hd',hb]) (by simp [v,deliver,hd,hm]) hv hs
    have hv' : deliver v dst x.val ((i+1)*w) = deliver st dst x.val ((i+1+1)*w) := by
      simp only [v, deliver, Function.update_idem, Nat.succ_mul, State.mk.injEq]
      exact ⟨trivial,trivial, by omega⟩
    rw [hv'] at hh
    rw [show 12*(i.succ+1)+6 = 12*(i+1)+6+12 by omega]
    exact rangeLoop_step hw hr hd hb hm hgo hh

/-- The exact bit offset and step count, for every terminating transcript. -/
theorem sampleRange_hit (p : Program) (hw : 1 < 2 ^ w) (hr : r ≤ w)
    (hd : modulus ≠ dst) (hd' : bound ≠ dst)
    (hb : st.regs bound = n) (hm : st.regs modulus = 2^r)
    (h : skipBits st.pos ω ∈ hit w r n i x) :
    Runs w p ω (sampleRange bound modulus dst) st .normal
      (deliver st dst x.val ((i+1)*w)) (12*(i+1)+9) := by
  let u := {st with regs := Function.update st.regs dst n}
  have hinit : Runs w p ω (.assign dst (.reg bound)) st .normal u 2 :=
    runs_assign_iff.mpr ⟨n, by simp [Expr.eval,hb],rfl,rfl,rfl⟩
  have hl := rangeLoop_hit (st := u) (p := p) hw hr hd hd' (by simp [u, hd', hb])
    (by simp [u, hd, hm]) (by simp [u]) h
  rw [show deliver u dst x.val ((i+1)*w) = deliver st dst x.val ((i+1)*w) by
    simp [deliver, u]] at hl
  exact runs_seq_iff.mpr (.inr ⟨u,2,_,hinit,hl,by omega⟩)

/-- The prefix sampler describes the actual machine, including the discarded bits. -/
theorem sampleRange_read (p : Program) (hw : 1 < 2 ^ w) (hr : r ≤ w)
    (hd : modulus ≠ dst) (hd' : bound ≠ dst)
    (hb : st.regs bound = n) (hm : st.regs modulus = 2^r)
    {q : ℕ} (h : RangeSampler.read w r n (skipBits st.pos ω) = some (q,x)) :
    ∃ i, q = (i+1)*w ∧
      Runs w p ω (sampleRange bound modulus dst) st .normal
        (deliver st dst x.val q) (12*(i+1)+9) ∧
      draws w r n (skipBits st.pos ω) = ((i+1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨i,hi,rfl⟩ := RangeSampler.read_iff.mp h
  exact ⟨i,rfl,sampleRange_hit p hw hr hd hd' hb hm hi, draws_hit hi⟩

/-- Sequentially composable finite-time probability contract. -/
theorem sampleRange_prob (p : Program) (hw : 1 < 2 ^ w) (hr : r ≤ w)
    (hn : n ≤ 2^r) (hsmall : 2^r ≤ 2*n)
    (hd : modulus ≠ dst) (hd' : bound ≠ dst) (t : ℕ) :
    ProbTriple w p (sampleRange bound modulus dst)
      (fun st => st.regs bound = n ∧ st.regs modulus = 2^r)
      (fun st o st' c => o = .normal ∧ ∃ (x : Fin n) (i : ℕ), i < t ∧
        st' = deliver st dst x.val ((i+1)*w) ∧ c = 12*(i+1)+9)
      (2⁻¹ ^ t) := by
  intro st hst
  refine (measure_mono (t := {ω | skipBits st.pos ω ∈ pending w r n t}) ?_).trans ?_
  · intro ω hω
    by_contra he
    obtain ⟨i,hi,x,hx⟩ := exists_hit he
    exact hω ⟨_,_,_,sampleRange_hit p hw hr hd hd' hst.1 hst.2 hx,
      rfl,x,i,hi,rfl,rfl⟩
  · unfold skipBits
    rw [coins_shift_preimage_eq _ (measurable_pending hr n t), pending_mass hr hn]
    exact pow_le_pow_left₀ bot_le (miss_half hsmall) _

end GraphicMI.Ram
