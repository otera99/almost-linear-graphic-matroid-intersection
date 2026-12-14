module

public import GraphicMI.Ram.Delivered
public import GraphicMI.Ram.TrialParamsWidth

/-! Uniform word widths and the joint mathematical and RAM guarantee
for one local pair or split. This includes compilation of both child
inputs. The recursive checks themselves are separate. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Reduction FlowDriver LGraph Filter

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2500000

def exponent (D : ℕ) := max 19 D

def factor (D b d : ℕ) := scale D + exponent D + 2*b + d + 40

structure Ready (Q : Program) (c D N b d j w : ℕ) (δ : ℝ) : Prop where
  allow : Allowance Q c D N b d (j+1) δ
  slack : Slack N j δ
  low : (scale D+1)*Ram.bits N ≤ w
  high : w ≤ Ram.bits N / 4000 * Ram.bits N
  setup : TrialParams.width N b d ≤ w
  word : (6+exponent D+1)*Ram.bits N ≤ w
  horizon : ∀ A ≤ N^d, max (trialRounds N b A) (scaledRounds N b A) ≤ (N+2)^4

def Uniform : Prop :=
  ∃ Q : Program, Q.IsDeterministic ∧ ∃ c : ℕ,
    (∀ f s, s ∈ code Q c f → s.NoRand) ∧
    ∀ b d : ℕ, ∃ D : ℕ, ∀ j H : ℕ, factor D b d ≤ H →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      factor D b d * Ram.bits N ≤ w → w ≤ H * Ram.bits N → Ready Q c D N b d j w δ

theorem uniform (solver : Reduction.Solver) : Uniform := by
  obtain ⟨Q,hq,c,hs⟩ := solver
  refine ⟨Q,hq,c,code_no_rand hq c,fun b d => ?_⟩
  obtain ⟨D,hD⟩ := hs b d
  refine ⟨D,fun j H _ δ hδ => ?_⟩
  filter_upwards [hD (j+1) δ hδ,eventually_slack j hδ,host_limit H,rounds_small b d]
    with N ha hs hl hr
  intro w hw hw'
  refine ⟨ha,hs,(Nat.mul_le_mul_right _ (by unfold factor; omega)).trans hw,hw'.trans hl,?_,
    (Nat.mul_le_mul_right _ (by unfold factor; omega)).trans hw,hr⟩
  exact (Nat.mul_le_mul (by unfold factor; omega : 2*b+d+20 ≤ factor D b d)
    (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right N 2)))).trans hw

variable {p Q : Program} {n r m N c D k l b d j A f w J : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (h : Ready Q c D N b d j w δ)
    (X : Source G N) (Y : Source H N) (hJ : J ≤ (N+2)^4) (hA : A ≤ N^d)

include h hJ hA

include X Y in
theorem Ready.limits :
    Limits N m n r D (exponent D) J 6 w (scaledRounds N b A) := by
  have hu := (le_max_right _ _).trans (h.horizon A hA)
  have := count_le h.allow.1 hJ hu
  exact source_limits X Y (le_max_left _ _) (le_max_right _ _) h.word (by omega) h.low h.high

variable (hp : p.HasAt f (code Q c f))
    (a : Fin m → ℤ) (ha : ∀ i, (a i).natAbs ≤ A)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)

include hp ha hk' hl'

theorem Ready.pair [NeZero k] [NeZero l] (hb : 0 < b) :
    Restart.Guarantee (ScaledPlan.attempt (X.pairPlan Y (prog Q c) (scale D+4) hk hl) a b A)
      (fun I => G.Packing k I ∧ H.Packing l I ∧ ∀ A,
        G.Packing k A ∧ H.Packing l A → (∑ i ∈ A, a i) ≤ ∑ i ∈ I, a i) (N^b) ∧
    ∀ (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) (z : ℕ × ℕ) (id : Fin m → ℕ),
    let u := perturb a N τ.1
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl u
    let state := P.state τ.2
    let s := state (scaledRounds N b A-1)
    let F := X.stage s.1.property
    let M := Y.stage s.2.property
    let Z := F.pair M
    let xs := values Z.order (Z.net k l u) Q c D N
    let I := ScaledPlan.run (X.pairPlan Y (prog Q c) (scale D+4) hk hl) a b A τ
    Budgeted p w f m N j δ (deliverPairSpec X Y (negCosts u z) k l
      (TrialDraw.values τ.2) (2*l*classBudget N) (fun i => (state i).1.val)
      (fun i => (state i).2.val)
      id I F.g M.g xs w (exponent D) J (scaledRounds N b A-1)) := by
  have hn := h.allow.1
  have hab (i : Fin m) : a i ≤ (A : ℤ) := by have := ha i; omega
  refine ⟨X.pair_guarantee Y _ _ hk hl hn hb hab,?_⟩
  intro τ z id
  exact children_pair X Y hp h.low h.high h.allow h.slack hA a ha hk hl hk' hl'
    (h.limits X Y hJ hA) τ z id

open Classical in
theorem Ready.split (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N) :
    let choose := X.splitRun (prog Q c) (scale D+4) hk hl hsize a b A
    (∀ τ, Disjoint (choose τ).toLeft (choose τ).toRight ∧
      ∀ I, G.Packing (k+l) I → (∑ i ∈ I, a i) ≤ ∑ i ∈ (choose τ).toLeft ∪ (choose τ).toRight, a i) ∧
    (Finset.univ.filter fun τ => ¬ ScaledSplit.Legal G k l (choose τ)).card * N^b ≤
      Fintype.card (ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) ∧
    ∀ (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) (z z₂ : ℕ × ℕ) (id : Fin m → ℕ),
    let u := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hsize u
    let state := P.state τ.2
    let s := state (scaledRounds N b A-1)
    let F := X.stage s.1.property
    let M := X.stage s.2.property
    let Z := F.split (s := s) M
    let xs := values Z.order (Z.net k l u) Q c D N
    let I := X.splitRun (prog Q c) (scale D+4) hk hl hsize a b A τ
    Budgeted p w f m N j δ (deliverSplitSpec X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l
      (TrialDraw.values τ.2) (2*l*classBudget N) (fun i => (state i).1.val)
      (fun i => (state i).2.val)
      id I.toLeft I.toRight F.g M.g xs w (exponent D) J (scaledRounds N b A-1)) := by
  have hn := h.allow.1
  have hab (i : Fin m) : a i ≤ (A : ℤ) := by have := ha i; omega
  intro choose
  refine ⟨X.split_correct _ _ hk hl hsize _,X.split_failures _ _ hk hl hsize (by omega) a hab b,?_⟩
  intro τ z z₂ id
  exact children_split X hp h.low h.high h.allow h.slack hA a ha hk hl hk' hl' hsize
    (h.limits X X hJ hA) τ z z₂ id

end GraphicMI.Ram.ForestRound
