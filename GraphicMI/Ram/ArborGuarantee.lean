module

public import GraphicMI.Ram.ArborInit
public import GraphicMI.Ram.ArborStep
public import GraphicMI.Ram.PackAdaptive

/-! Charge preprocessing, binary search, verification and retries in
one execution from the raw endpoint columns. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM Sampling MeasureTheory Fresh.Arbor
open scoped ENNReal

variable {W N m n b R i r t z γ : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {code : List Stmt} {ω : Bits}
    {Rnd : Attempt (Boundary G)} {bill : Sampling.Cost} {B : Boundary G}

def entry (R : ℕ) : Stmt := .seq init (first R 4)

def program (R : ℕ) (code : List Stmt) : Program :=
  ⟨[entry R,copyWords] ++ (prepare ++ code)⟩

theorem link (R code) : (program R code).HasAt 4 code :=
  Program.hasAt_append_right (l₁ := [entry R,copyWords])
    (Program.hasAt_append_right (l₁ := prepare) (Program.hasAt_self _))

theorem copy (R code) : (program R code).HasAt 1 [copyWords] :=
  Program.hasAt_append_mid [entry R] [copyWords] _

theorem setup (R code) : (program R code).HasAt 2 prepare :=
  Program.hasAt_append_mid [entry R,copyWords] prepare _

def front (m : ℕ) := 28*m+61
def extra (m : ℕ) := argsSize args + front m

theorem overhead (hm : m ≤ N) :
    extra m + Repeat.overhead (words G N b) len ≤ 1000*(N+2) := by
  have ha : argsSize args ≤ 100 := by decide
  have hl : len.size ≤ 15 := by decide
  rw [extra,front,Repeat.overhead,words_length]
  omega

theorem room (hγ : 4 ≤ γ) (hm : m ≤ N) (hR : 4 ≤ R)
    (hs : 1+block R*ArborTrial.stride m ≤ (N+2)^1) :
    Repeat.Room (words G N b) (wordSize γ (raw G N b)) N R (ArborTrial.stride m) := by
  let xs := raw G N b
  let W := wordSize γ xs
  have hc : 1 ≤ γ := by omega
  have hv : N+2 ≤ xs.length + xs.foldr max 0 + 2 :=
    Nat.add_le_add_right ((le_fold_max size_mem).trans (Nat.le_add_left _ _)) _
  have hp : (N+2)^4 < 2^W :=
    ((Nat.pow_le_pow_left hv 4).trans
      (Nat.pow_le_pow_right (by omega) hγ)).trans_lt (pow_lt_two_pow_wordSize hc xs)
  have hW := (Nat.le_self_pow (by decide : 4 ≠ 0) (N+2)).trans_lt hp
  have hh : (words G N b).length ≤ (N+2)^4 := by
    have hp' : 8 ≤ (N+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 3
    rw [words_length]
    exact (show 4+4*m ≤ 8*(N+2) by omega).trans
      ((Nat.mul_le_mul_right _ hp').trans_eq (pow_succ _ _).symm)
  refine ⟨hh.trans_lt hp,?_,?_,?_,hs⟩
  · have ht := hh.trans ((Nat.pow_le_pow_right (by omega) hR).trans (below N R))
    unfold frontier
    omega
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact lt_two_pow_wordSize_of_mem hc h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      exact lt_trans (by omega : 1 < N+2) hW
  · have h := Nat.le_mul_of_pos_right (block R) (by unfold ArborTrial.stride; omega :
        0 < ArborTrial.stride m)
    rw [pow_one] at hs
    exact lt_trans (show block R < N+2 by omega) hW

set_option maxHeartbeats 800000 in
theorem runsTo
    (ht : ArborTrial.Trial G (program R code) 4 W N b R Rnd bill t)
    (h : Repeat.Room (words G N b) W N R (ArborTrial.stride m))
    (hj : ω ∈ Rnd.pending i) (hq : Rnd.read ((Rnd.rest^[i]) ω) = some (r,some B)) :
    ∃ u, RunsTo W (program R code) (raw G N b) ω (ArborTrial.output B) u ∧
      (u:ℝ≥0∞) ≤ Rnd.block (block R) (Repeat.charge N R)
        (Repeat.due (words G N b) len (t+extra m) bill) ω := by
  have hx := h.width
  rw [words_length] at hx
  obtain ⟨u,hu,hcost⟩ := init_runs ω (setup R code) hx
    (fun _ hv => h.words _ (List.mem_append_left _ hv))
  obtain ⟨s,v,hv,hout,hc⟩ := Repeat.body_runs (step ht hx) h (copy R code) hj hq
  have run : Runs W (program R code) ω (entry R) (start (raw G N b))
      (.returned (ArborTrial.output B).length) s (u+v+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,hu,hv,rfl⟩)
  refine ⟨_,runsTo_of_entry rfl (by rw [raw_length]; omega) run rfl hout,?_⟩
  have hs := PackCompare.prepend hj hq R N (front m)
    (t+argsSize args + Repeat.overhead (words G N b) len) bill
  rw [extra,←Nat.add_assoc]
  unfold Repeat.due
  rw [add_right_comm (t+argsSize args) (front m)]
  refine le_trans ?_ ((add_le_add_left hc _).trans hs)
  rw [←Nat.cast_add]
  exact Nat.cast_le.mpr (by unfold front; omega)

theorem verified
    (ht : ArborTrial.Trial G (program R code) 4 W N (b+3) R Rnd bill t)
    (h : Repeat.Room (words G N (b+3)) W N R (ArborTrial.stride m))
    (ha : Estimate Rnd Boundary.Valid bill z (N^(b+1))) (hN : 2 ≤ N)
    (hL : 1000 ≤ ((N:ℝ)+2)^(δ/2)) (hm : m ≤ N)
    (hc : ((t+50*z : ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^(δ/2))
    (hall : Allowance N b z δ) :
    Repeat.Guarantee W (program R code) (raw G N (b+3)) (ArborTrial.output (G := G)) Boundary.Valid
      (Repeat.limit N δ) (Repeat.limit N δ) ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  let T := ((t+extra m+Repeat.overhead (words G N (b+3)) len:ℕ):ℝ≥0∞)
  let total := Rnd.block (block R) (Repeat.charge N R)
    (Repeat.due (words G N (b+3)) len (t+extra m) bill)
  have run : ∀ᵐ ω ∂coins, ∃ (B : Boundary G) (u : ℕ), RunsTo W (program R code) (raw G N (b+3)) ω
      (ArborTrial.output B) u ∧ B.Valid ∧ (u:ℝ≥0∞) ≤ total ω := by
    filter_upwards [(ha.restart T).1] with ω hω
    obtain ⟨i,r,B,hj,hq,hv⟩ := hω
    obtain ⟨u,hu,hpaid⟩ := runsTo ht h hj hq
    exact ⟨B,u,hu,hv,hpaid⟩
  have hb : Repeat.runtime W (program R code) (raw G N (b+3)) ≤ᵐ[coins] total := by
    filter_upwards [run] with ω hω
    obtain ⟨_,_,hr,_,hu⟩ := hω
    exact (Repeat.runtime_eq hr).le.trans hu
  obtain ⟨hmean,htail⟩ := ha.high_probability hN (le_refl (Repeat.charge N R)) T
  have hs : T ≤ ENNReal.ofReal (4*((N:ℝ)+2)^(1+δ/2)) :=
    Repeat.slack hL hm (overhead hm) hc
  obtain ⟨h₁,h₂⟩ := hall.ennreal
  refine ⟨fun {_ _ _} hr => Repeat.all_outputs
      (P := fun ys => ∃ B : Boundary G, B.Valid ∧ ArborTrial.output B = ys) ?_ hr,?_,
    (lintegral_mono_ae hb).trans (hmean.trans (le_trans (by gcongr) h₁)),?_⟩
  · filter_upwards [run] with ω hω
    obtain ⟨B,u,hr,hv,_⟩ := hω
    exact ⟨_,u,hr,B,hv,rfl⟩
  · filter_upwards [run] with ω hω
    obtain ⟨B,u,hr,_⟩ := hω
    exact ⟨_,u,hr⟩
  · refine (measure_mono_ae ?_).trans htail
    filter_upwards [hb] with ω hω
    exact fun hlt => lt_of_le_of_lt (le_trans (by gcongr) h₂) (lt_of_lt_of_le hlt hω)

end GraphicMI.Ram.ArborEntry
