/-
The oracle entry proof specializes RankRuns.lean and
WordRAM/Sep/OracleSpec.lean from https://github.com/mahdi-jfri/WordRam
at revision d9587a3f2aaec7e28160e92cfd52fce0f5764766.
Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.RankPerturb

/-! Actual runs and comparison logs for score ranking followed by perturbation. -/

@[expose] public section
namespace GraphicMI.Ram.Perturb

open WordRAM WordRAM.Sep WordRAM.Std

variable {n m w N b : ℕ} (q : Rank.Queries) (a : Fin n → ℤ)
  (id : Fin m → Fin n) (ξ : Fin m → Fin (perturbRange N b)) (weight : Bool) (ω : ℕ → Bool)

theorem program_fits (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hw : width N b 1 ≤ w) :
    (input id ξ weight N).length + extra n m < 2^w ∧
    bound N (perturbRange N b) N < 2^w ∧
    ∀ x ∈ input id ξ weight N, x < 2^w := by
  have hh : Nat.log 2 N + 1 + 4 ≤ w := by
    unfold width at hw
    have h := Nat.mul_le_mul_right (Nat.log 2 N + 1) (show 5 ≤ b+1+8 by omega)
    omega
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [pow_add] at hv
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hfit : 5+8*N < 2^w := by omega
  have hf := width_fits (b := b) hN (show N ≤ N^1 by simp)
  have hb := hf.2.2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have hr : perturbRange N b < 2^w := by unfold bound at hb; omega
  refine ⟨?_,hb,?_⟩
  · rw [input_length]; unfold extra; omega
  · intro x hx
    have hw' : weight.toNat ≤ 1 := by cases weight <;> decide
    simp [input,indices,draws] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> omega

theorem runs (hq : Rank.Total q) (he : Encodes a (Rank.scores q n) weight)
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (ha : ∀ i, (a i).natAbs ≤ N)
    (hw : width N b 1 ≤ w) :
    ∃ t log,
      RunsToO (Rank.oracle q) w prog () (input id ξ weight N) ω (output a id ξ weight N) () t ∧
      RunsToO (Rank.oracle q).withLog w prog ((),[]) (input id ξ weight N) ω
        (output a id ξ weight N) ((),log) t ∧ log.length ≤ t ∧ t ≤ time n m + 2 := by
  let xs := input id ξ weight N
  let ys := output a id ξ weight N
  obtain ⟨hs,hb,hwds⟩ := program_fits id ξ weight hN hn hm hw
  have hO : (Rank.oracle q).call 0 = none := rfl
  have h := main_meets q a id ξ weight hq he (by omega) ha hs hb
  simp only [OMeets,hO] at h
  obtain ⟨body,hp,ht⟩ := h
  have hmem : ∀ i, initMem xs i < 2 ^ w := by
    intro i
    by_cases hi : i < xs.length
    · rw [initMem,List.getD_eq_getElem _ _ hi]
      exact hwds _ (List.getElem_mem _)
    · rw [zeroFrom_initMem xs i (by omega)]
      omega
  have hh : ListAt (initMem xs) 0 (xs ++ List.replicate (extra n m) 0) :=
    listAt_append.mpr ⟨listAt_initMem xs,
      (zeroFrom_initMem xs).listAt_replicate (by omega)⟩
  have hlen : xs.length < 2^w := (Nat.le_add_right _ _).trans_lt hs
  obtain ⟨heap,hl,hin,hok⟩ := Assn.exists_list_of_listAt (w := w) hh
    (by rw [List.length_append,List.length_replicate,zero_add]; exact hs.le)
  have hpre : (⌜argRegs [xs.length] = argRegs [xs.length] ∧ True⌝ *
      (mainSpec a id ξ weight N).pre () [xs.length] ()) heap (time n m) :=
    Assn.pure_mul_apply.mpr ⟨⟨rfl,trivial⟩,Assn.pure_credits_apply.mpr
      ⟨rfl,by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o,st,ds,k,_,hr,⟨_,post⟩,hst,_,_,_,_,hk⟩ :=
    (ht () [xs.length] ()).runs (fun _ _ _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [xs.length] (initMem xs) 0) hpre hin (fun a v ha => ⟨hok a v ha,rfl⟩)
      (wordsOk_startState (by simp; omega) hmem) ω
  obtain ⟨_,_,_,_,hd,rfl,_,hout,_⟩ := post
  obtain ⟨hv,hres⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st.mem 0 ys := Assn.listAt_of_list hres ((Heap.in_union hd).mp hst).1
  change o.value = ys.length at hv
  have hr' : RunsToO (Rank.oracle q) w prog () xs ω ys () (argsSize [.const xs.length]+k+1) := by
    apply runsToO_iff_exists_runsO.mpr
    refine ⟨.normal,{st with regs := Function.update (fun _ => 0) 0 o.value},
      (runsO_call_proc_iff hO).mpr ⟨[xs.length],body,o,st,k,
        by simp only [evalArgsOut,Expr.evalOut,ite_eq_left hlen],
        hp,hr,rfl,rfl,rfl⟩,?_,?_⟩
    · simp [Rank.oracle]
    · simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi hj => ?_
      simp only [List.getElem_map,List.getElem_range]
      simpa using (hat i hi).symm
  obtain ⟨log,hlog,hc⟩ := Rank.log_runsTo hr'
  exact ⟨_,log,hr',hlog,hc,by simp only [argsSize,Expr.size]; omega⟩

theorem time_bound (hn : n ≤ N) (hm : m ≤ N) :
    time n m + 2 ≤ 1800 * (N+1)*(Nat.log 2 N + 1) := by
  have hc : Nat.clog 2 n ≤ Nat.log 2 N + 1 :=
    Nat.clog_le_of_le_pow (hn.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le)
  unfold time msortCost
  nlinarith [Nat.mul_le_mul hn hc]

def Ranked : Prop :=
  let w := width N b 1
  ∃ t log,
    RunsToO (Rank.oracle q) w prog () (input id ξ weight N) ω (output a id ξ weight N) () t ∧
    RunsToO (Rank.oracle q).withLog w prog ((),[]) (input id ξ weight N) ω
      (output a id ξ weight N) ((),log) t ∧ log.length ≤ t ∧
      t ≤ 1800*(N+1)*(Nat.log 2 N+1)

variable {E : Type*} [Fintype E] (f : Fin n ≃ E) (u : E → ℝ)

theorem real_weights (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) :
    Ranked (Rank.weights f u) (weightScore u ∘ f) id ξ true ω := by
  have hcard : Fintype.card E = n := (Fintype.card_congr f.symm).trans (Fintype.card_fin n)
  have he : Encodes (weightScore u ∘ f) (Rank.scores (Rank.weights f u) n) true := by
    refine ⟨List.length_ofFn,fun i => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [Rank.scores])]
    simpa [Rank.scores] using Rank.decode_weight f u i
  have ha : ∀ i, ((weightScore u ∘ f) i).natAbs ≤ N := by
    intro i
    have h := weightScore_bounds u (f i)
    simp only [Function.comp_apply]
    omega
  obtain ⟨t,log,hr,hl,hc,ht⟩ := runs _ _ id ξ _ ω (Rank.weights_total f u) he hN hn hm ha le_rfl
  exact ⟨t,log,hr,hl,hc,ht.trans (time_bound hn hm)⟩

theorem real_costs (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) :
    Ranked (Rank.costs f u) (costScore u ∘ f) id ξ false ω := by
  have hcard : Fintype.card E = n := (Fintype.card_congr f.symm).trans (Fintype.card_fin n)
  have he : Encodes (costScore u ∘ f) (Rank.scores (Rank.costs f u) n) false := by
    refine ⟨List.length_ofFn,fun i => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [Rank.scores])]
    simpa [Rank.scores] using Rank.rank_cost f u i
  have ha : ∀ i, ((costScore u ∘ f) i).natAbs ≤ N := by
    intro i
    have h := costScore_bounds u (f i)
    simp only [Function.comp_apply]
    omega
  obtain ⟨t,log,hr,hl,hc,ht⟩ := runs _ _ id ξ _ ω (Rank.costs_total f u) he hN hn hm ha le_rfl
  exact ⟨t,log,hr,hl,hc,ht.trans (time_bound hn hm)⟩

omit [Fintype E] in
/-- The local enumeration may repeat global labels, in particular
the two copies of a split instance use the original score. -/
theorem objective_reindex {D : Type*} (g : Fin m ≃ D) (v : D → E)
    (a : E → ℤ) (ζ : D → Fin (perturbRange N b)) (i : Fin m) :
    objective (a ∘ f) (fun j => f.symm (v (g j))) (ζ ∘ g) false N i =
      -perturb (a ∘ v) N ζ (g i) := by
  simp [objective,perturb,score]

end GraphicMI.Ram.Perturb
