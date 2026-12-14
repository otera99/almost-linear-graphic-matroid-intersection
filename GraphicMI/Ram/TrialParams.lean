module

public import GraphicMI.Ram.TrialParamsBits

/-!
# Compute all trial dimensions in a fixed block of word RAM

N can be an upper bound shared by many smaller subproblems. Both horizons
are computed at the same profit bound A. The ordinary trial takes k=l=1.
The final field is the divisor for the two scaled update selectors.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialParams
open WordRAM WordRAM.Sep WordRAM.Std

wram_def compute (lg pw run : ℕ) (N,b,A,k,l,out) {
  a := lg(2*N)
  D := 1+a
  h := lg(2*D)
  K := 1 <<< h
  x := pw(N,b+1)
  q := 2*x
  r := lg(q)
  R := 1 <<< r
  U := N*((N*R+1)*A+R)+1
  s := run(q,U,K)
  t := run(q,U,2*K)
  v := lg(k)
  z := lg(l)
  mem[out] := D
  mem[out+1] := K
  mem[out+2] := R
  mem[out+3] := s
  mem[out+4] := t
  mem[out+5] := 2*k*K*(2*l*K)
  mem[out+6] := v
  mem[out+7] := 1 <<< v
  mem[out+8] := z
  mem[out+9] := 1 <<< z
  mem[out+10] := 2*l*K
  return 0
}

def block (j : ℕ) : List Stmt :=
  [compute (j+1) (j+2) (j+3),clog2 (j+4),power,rounds (j+1),bitLength]

theorem no_rand (j : ℕ) (s : Stmt) (hs : s ∈ block j) : s.NoRand := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

def output (N b A k l : ℕ) : List ℕ :=
  [depth N,classBudget N,perturbRange N b,trialRounds N b A,scaledRounds N b A,
    scaledAlphabet k l N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,
    2*l*classBudget N]

def spec (N b A k l w : ℕ) : Spec Unit where
  pre _ args := ⨆ (out : ℕ), ⌜args = [N,b,A,k,l,out] ∧ out+11 < 2^w⌝ * Assn.free out 11
  post _ args r := ⨆ (out : ℕ), ⌜args = [N,b,A,k,l,out] ∧ r=0⌝ *
    Assn.list out (output N b A k l)

def time (b w : ℕ) := 100*w+20*b+500

variable {N b d A k l j w : ℕ} {p : Program}

theorem scale_lt (h : limit N b A < 2^w) : N*perturbRange N b+1 < 2^w := by
  unfold limit profitBudget at h
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left N
    (Nat.le_add_left _ _)) _) h

theorem value_lt (hN : 0 < N) (h : limit N b A < 2^w) :
    (N*perturbRange N b+1)*A+perturbRange N b < 2^w := by
  unfold limit profitBudget at h
  exact (Nat.le_mul_of_pos_left _ hN).trans_lt (Nat.lt_of_succ_lt h)

theorem shift (n : ℕ) : 1 <<< Nat.clog 2 n = 2^Nat.clog 2 n := by simp [Nat.shiftLeft_eq]

set_option maxHeartbeats 2200000 in
theorem compute_meets (hp : p.HasAt j (block j)) (hN : 2 ≤ N) (hA : A ≤ N^d)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N) (hw : width N b d ≤ w) :
    Meets w p j ((spec N b A k l w).withCost fun _ _ => time b w) := by
  have hand := fits hN hA hk' hl' hw
  have h0 : p.procs[j]? = some (compute (j+1) (j+2) (j+3)) := hp 0 (by simp [block])
  have hg := log_meets (p := p) (i := j+1) (j := j+4) (hp 1 (by simp [block]))
    (hp 4 (by simp [block])) (lt_trans (by decide) hand.small)
  have hq : 2*N^(b+1) < 2^w := hand.size
  have hw' := power_meets (p := p) (i := j+2) (N := N) (b := b+1) (w := w)
    (hp 2 (by simp [block])) (by omega) (by omega)
  have hr := rounds_meets (p := p) (i := j+3) (hp 3 (by simp [block])) hg N b A
  have hmall := scale_lt hand.profit
  have hval := value_lt (by omega : 0 < N) hand.profit
  have hu : N*((N*perturbRange N b+1)*A+perturbRange N b)+1 < 2^w := hand.profit
  have hprod := (Nat.le_mul_of_pos_right _ (classBudget_pos N)).trans_lt hand.unscaled
  have h₁ : 2*k*classBudget N*(2*l*classBudget N) < 2^w := hand.alphabet
  have h₂ := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) hk)
    (classBudget_pos N))).trans_lt h₁
  have h₃ := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) hl)
    (classBudget_pos N))).trans_lt h₁
  have ht : roundBudget N b (classBudget N) (limit N b A) < 2^w := hand.rounds
  have ht' : roundBudget N b (2*classBudget N) (limit N b A) < 2^w := hand.long
  have hK : 1 <<< Nat.clog 2 (2*depth N) = classBudget N := shift _
  have hR : 1 <<< Nat.clog 2 (sizeArg N b) = perturbRange N b := shift _
  have hv := shift k
  have hz := shift l
  have hkv := (scaled_sample_size hk).2
  have hlv := (scaled_sample_size hl).2
  rcases hand with ⟨hsmall,hb,h2n,hdepth,hclass,harg,hrange,hbudget,hshort,hlong,_,_,_⟩
  have hd : 1+Nat.clog 2 (2*N) = depth N := rfl
  sep_enter
  have hzero : Assn.free out 11 = Assn.list out [0,0,0,0,0,0,0,0,0,0,0] := rfl
  sep_apply hzero
  sep_step from (2*N)
  sep_step
  rw [ha,hd]
  sep_step from (2*depth N)
  sep_step
  rw [hh_1,hK]
  sep_step from ()
  sep_step
  have he : 2*N^(b+1) = sizeArg N b := rfl
  rw [hx_1,he]
  sep_step from (sizeArg N b)
  sep_step
  rw [hr_1,hR]
  sep_step
  change U = limit N b A at hU
  subst U
  sep_step from (classBudget N)
  sep_step from (2*classBudget N)
  sep_step from k
  sep_step from l
  sep_run
  all_goals first | (unfold time; omega) | (rw [hs,ht_1,hv,hz]; rfl)

theorem Fits.span_lt (h : Fits N b A k l w) {m : ℕ} (hm : m ≤ 2*N) :
    depth N * m < 2^w := by
  have hn : N ≤ sizeArg N b * limit N b A := by
    have hn₁ : N ≤ N^(b+1) := Nat.le_pow (Nat.succ_pos _)
    exact hn₁.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right _ (profitBudget_pos _ _ _)))
  calc
    _ ≤ depth N * (2*N) := Nat.mul_le_mul_left _ hm
    _ = N * (2*depth N) := by ac_rfl
    _ ≤ sizeArg N b * limit N b A * classBudget N := Nat.mul_le_mul hn (classBudget_lower _)
    _ < 2^w := h.unscaled

end GraphicMI.Ram.TrialParams
