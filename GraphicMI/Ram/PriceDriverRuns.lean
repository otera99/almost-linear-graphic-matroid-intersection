module

public import GraphicMI.Ram.PriceDriver

/-! Word size, space and cost of the linked price routine. -/

@[expose] public section

namespace GraphicMI.Ram.PriceDriver
open WordRAM MinCostFlow Difference

variable {n m p r N D : ℕ} {I : Instance} (G : Arcs n p)
  (o : Fin n) (U B : ℕ) (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin n)

theorem input_bound (hv : I.IsValid) (h : Controlled I N r) (hn : n ≤ (N+2)^(r+1))
    (hm : m ≤ N) (hp : p = I.m) (hu : U ≤ (N+2)^(r+1)) (hb : B ≤ (N+2)^(r+1))
    (ha : ∀ i, a i ≤ 2*(N+2)^(r+1)) (hj : ∀ i, idx i < n+2)
    (hc : ∀ i, G.cost i ≤ 2*(N+2)^(r+1)) :
    let xs := input N I G o U B a idx S k
    xs.length + xs.foldr max 0 + 2 ≤ 100*((N+2)^(r+1)+2)^2 := by
  let M := (N+2)^(r+1)
  have hN : N+2 ≤ M := Nat.le_pow (Nat.succ_pos _)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hf : (fields I).length ≤ 2+6*M := by rw [fields_length I hv]; unfold M; omega
  have hr := Field.rows_bound _ (field_magnitude hv h₁ h₂ h₃ h₄)
  have hmax : (input N I G o U B a idx S k).foldr max 0 ≤ 2+6*M := by
    apply fold_max_le
    intro x hx
    simp only [input,List.mem_append,List.mem_ofFn,List.mem_replicate,Restrict.bitmap,
      Arcs.fromCells,Arcs.toCells,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((((((((((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) |
      ⟨_,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨_,rfl⟩) | hx) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · have := ha i
      omega
    · have := hj i
      omega
    · split <;> omega
    all_goals first | omega | (have := hr _ hx; omega) | (have := hc i; omega)
  dsimp only
  rw [input_length]
  change _ ≤ 100*(M+2)^2
  refine le_trans (b := 40*(M+2)) (by omega) ?_
  nlinarith only [Nat.zero_le M,Nat.zero_le (M^2)]

variable {Q : Program} {c time : ℕ} {args : List Expr} {out : List ℕ}

set_option maxHeartbeats 900000 in
theorem runs (L : Labels) (dist : Fin n → ℕ)
    (host : Hosted Q c D N args I out time) (hx : Readback I out (List.ofFn G.flow))
    (hN : FlowDriver.widthBound r * bits N ≤ bits N / 4000 * bits N)
    (hD : D ≤ r) (hn : n ≤ (N+2)^(r+1)) (hm : m ≤ N) (hu : L.U ≤ (N+2)^(r+1))
    (hb : B ≤ (N+2)^(r+1)) (ha : ∀ i, a i ≤ 2*(N+2)^(r+1))
    (hj : ∀ i, idx i < n+2) (hc : ∀ i, G.cost i ≤ 2*(N+2)^(r+1))
    (ht : G.Tight L) (hre : G.Reaches o) (ho : L.D o = 0)
    (hd : values L n = List.ofFn dist) :
    let xs := input N I G o L.U B a idx S k
    let w := wordSize (FlowDriver.scale r+4) xs
    w ≤ FlowDriver.widthBound r * bits N ∧
    ∀ ω, ∃ s, RunsTo w (prog Q c) xs ω (PriceColumns.result B a idx S dist k) s ∧
      s ≤ time+800*(n+p+1)*(Nat.log 2 n+1)+80*m+300 := by
  intro xs w
  have hv := host.1.1
  have h : Controlled I N r := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := host.2.1
    have hp := Nat.pow_le_pow_right (by omega : 0 < N+2) (Nat.succ_le_succ hD)
    exact ⟨h₁.trans hp,h₂.trans hp,h₃.trans hp,h₄.trans hp⟩
  have hp : p = I.m := by simpa using hx.2.1
  have hx' := input_bound G o L.U B a idx S k hv h hn hm hp hu hb ha hj hc
  have hupp : w ≤ FlowDriver.widthBound r * bits N :=
    word_bound (FlowDriver.scale r+4) N (r+1) xs hx'
  have hlow : 2^(FlowDriver.scale r*bits N)*16 ≤ 2^w :=
    FlowDriver.input_room (FlowDriver.scale r) xs (show N ∈ xs by simp [xs,input])
  have hs := FlowDriver.scale_bound N r
  have hi : xs.length + xs.foldr max 0 + 2 ≤ 2^(FlowDriver.scale r*bits N) := hx'.trans hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hk := (base_bound hv h₁ h₂ h₃ h₄).trans hs
  have he := (encoding_bound I hv _ h₁ h₂ h₃ h₄).trans hs
  have hr : r+1 ≤ FlowDriver.scale r := by unfold FlowDriver.scale; omega
  have hsub := host.2.2.1.choose_spec.2.1.trans (Nat.mul_le_mul_right _
    (hD.trans (Nat.le_succ r |>.trans hr)))
  have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide) hsub
  have hpos : 1 ≤ 2^(FlowDriver.scale r * bits N) := Nat.one_le_two_pow
  have hfit := (below N (r+1)).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ hr))
  have hprog := main_meets G o B a idx S k L dist host hx (hupp.trans hN)
    (by omega) (by omega) (by rw [pow_succ]; omega) (by omega) (fun i => by
      have := ha i
      omega) hj ht hre ho hd
  refine ⟨hupp,fun ω => ?_⟩
  obtain ⟨s,hg,htime⟩ := runsTo_any_output hprog (by omega) (by omega)
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) ω
  have hcost := Arcs.cost_le (n := n) (m := p)
  exact ⟨s,hg,by omega⟩

end GraphicMI.Ram.PriceDriver
