module

public import GraphicMI.Ram.RunSplit
public import GraphicMI.Ram.ForestSplitSteps

/-! Execute all rounds for a perturbed pair or split. The last gate
counts and the actual solver output are retained. Time is summed
over exactly the same sequence of inputs and applies to every tape. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Reduction FlowDriver LGraph

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

def program (Q : Program) (c f : ℕ) :=
  [trialRun (f+1) (f+2),loop (f+2)] ++ steps Q c (f+2)

theorem spent_last {R : ℕ} (t : Fin R → ℕ) (hR : 0 < R) :
    spent t (R-1) + t ⟨R-1,by omega⟩ = ∑ i, t i := by
  rw [← spent_step t (show R-1 < R by omega),Nat.sub_add_cancel hR,spent_all]

theorem scaled_positive {N : ℕ} (hN : 2 ≤ N) (b A : ℕ) : 0 < scaledRounds N b A :=
  roundBudget_pos (by omega) (Nat.mul_pos (by decide) (classBudget_pos _)) (profitBudget_pos _ _ _) _

def Budgeted (p : Program) (w f m N j : ℕ) (δ : ℝ) (S : Spec Unit) : Prop :=
  ∃ time : ℕ, Meets w p f (S.withCost fun _ _ => time) ∧
    Real.log ((N : ℝ)+2)^j * (time : ℝ) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ

variable {p Q : Program} {n r m N c D k l b d j A f w J W e : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N) (hp : p.HasAt f (program Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (h : Allowance Q c D N b d j δ)
    (hA : A ≤ N^d) (a : Fin m → ℤ) (ha : ∀ i, (a i).natAbs ≤ A)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)

include hp

theorem program_parts :
    p.procs[f]? = some (trialRun (f+1) (f+2)) ∧
    p.procs[f+1]? = some (loop (f+2)) ∧ p.HasAt (f+2) (steps Q c (f+2)) :=
  ⟨hp.head,hp.get (i := 1) (by simp [program]),tail_at hp⟩

include hlo hhi h hA ha hk' hl'

theorem scaled_pair
    (L : Limits N m n r D e J W w (scaledRounds N b A))
    (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) (z : ℕ × ℕ) :
    let u := perturb a N τ.1
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl u
    let state := P.state τ.2
    let s := state (scaledRounds N b A-1)
    let F := X.stage s.1.property
    let M := Y.stage s.2.property
    let Z := F.pair M
    let xs := values Z.order (Z.net k l u) Q c D N
    Budgeted p w f m N j δ (runPairSpec X Y (negCosts u z) k l
      (TrialDraw.values τ.2) (2*l*classBudget N) (fun i => (state i).1.val)
      (fun i => (state i).2.val) F.g M.g xs w e J (scaledRounds N b A-1)) := by
  intro u P state s F M Z xs
  obtain ⟨hgo,hloop,hstep⟩ := program_parts hp
  obtain ⟨t,hcall,htime⟩ := Project.pair_trace X Y h hA a ha hk hl hk' hl' τ
  have hR := scaled_positive h.1 b A
  let last : Fin (scaledRounds N b A) := ⟨scaledRounds N b A-1,by omega⟩
  have ht (i : Fin (scaledRounds N b A)) :
      pairStep X Y (negCosts u z) k l (TrialDraw.values τ.2)
        (2*l*classBudget N) (fun i => (state i).1.val) (fun i => (state i).2.val)
        p Q (f+2) w c D i.val (t i) := by
    let s := state i.val
    obtain ⟨hr,hc⟩ := hcall i
    have hd := TrialDraw.indices_scaled (at_indices hstep) (w := w) τ.2 (Project.index i)
    exact ⟨s.1.property,s.2.property,_,pair_at X Y hstep hlo hhi s.1.property s.2.property z hd hr hc⟩
  have hv : scaledRounds N b A-1 ≤ scaledRounds N b A := Nat.sub_le _ _
  have hpre := loop_pair X Y (negCosts u z) k l (TrialDraw.values τ.2)
    (2*l*classBudget N) (fun i => (state i).1.val) (fun i => (state i).2.val) t
    hloop (L.prefix hv) hv ht
  have hd := TrialDraw.indices_scaled (at_indices hstep) (w := w) τ.2 (Project.index last)
  obtain ⟨hr,hc⟩ := hcall last
  obtain ⟨B,hx⟩ := pair_at X Y hstep hlo hhi s.1.property s.2.property z hd hr hc
  refine ⟨∑ i, t i,?_,by simpa only [Nat.cast_sum] using htime⟩
  rw [← spent_last t hR]
  exact run_pair X Y (negCosts u z) k l (TrialDraw.values τ.2)
    (2*l*classBudget N) (fun i => (state i).1.val) (fun i => (state i).2.val)
    s.1.property s.2.property hgo (L.prefix (by omega)) hpre B hx

theorem scaled_split (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (L : Limits N m n n D e J W w (scaledRounds N b A))
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) (z z₂ : ℕ × ℕ) :
    let u := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hsize u
    let state := P.state τ.2
    let s := state (scaledRounds N b A-1)
    let F := X.stage s.1.property
    let M := X.stage s.2.property
    let Z := F.split (s := s) M
    let xs := values Z.order (Z.net k l u) Q c D N
    Budgeted p w f m N j δ (runSplitSpec X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l
      (TrialDraw.values τ.2) (2*l*classBudget N) (fun i => (state i).1.val)
      (fun i => (state i).2.val) F.g M.g xs w e J (scaledRounds N b A-1)) := by
  intro u P state s F M Z xs
  obtain ⟨hgo,hloop,hstep⟩ := program_parts hp
  obtain ⟨t,hcall,htime⟩ := Project.split_trace X h hA a ha hk hl hk' hl' hsize τ
  have hR := scaled_positive h.1 b A
  let last : Fin (scaledRounds N b A) := ⟨scaledRounds N b A-1,by omega⟩
  have ht (i : Fin (scaledRounds N b A)) :
      splitStep X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l (TrialDraw.values τ.2)
        (2*l*classBudget N) (fun i => (state i).1.val) (fun i => (state i).2.val)
        p Q (f+2) w c D i.val (t i) := by
    let s := state i.val
    obtain ⟨hr,hc⟩ := hcall i
    have hd := TrialDraw.indices_scaled (at_indices hstep) (w := w) τ.2 (Project.index i)
    exact ⟨s.1.property,s.2.property,_,split_at X hstep hlo hhi s z z₂ hd hr hc⟩
  have hv : scaledRounds N b A-1 ≤ scaledRounds N b A := Nat.sub_le _ _
  have hpre := loop_split X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l (TrialDraw.values τ.2)
    (2*l*classBudget N) (fun i => (state i).1.val) (fun i => (state i).2.val) t
    hloop (L.prefix hv) hv ht
  have hd := TrialDraw.indices_scaled (at_indices hstep) (w := w) τ.2 (Project.index last)
  obtain ⟨hr,hc⟩ := hcall last
  obtain ⟨B,hx⟩ := split_at X hstep hlo hhi s z z₂ hd hr hc
  refine ⟨∑ i, t i,?_,by simpa only [Nat.cast_sum] using htime⟩
  rw [← spent_last t hR]
  exact run_split X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l (TrialDraw.values τ.2)
    (2*l*classBudget N) (fun i => (state i).1.val) (fun i => (state i).2.val)
    s.1.property s.2.property hgo (L.prefix (by omega)) hpre B hx

end GraphicMI.Ram.ForestRound
