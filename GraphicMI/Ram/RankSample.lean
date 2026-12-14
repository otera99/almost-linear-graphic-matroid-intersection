module

public import GraphicMI.Ram.RankPerturbRuns
public import GraphicMI.Ram.PerturbSampleMain
public import GraphicMI.Ram.OracleResume
import Mathlib.Tactic.IntervalCases

/-!
# A full sampled comparison program

Sample the independent local perturbations in memory just after the
input. The deterministic ranking program can then run on this extended
array without advancing the bit position.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb.RankSample

open WordRAM WordRAM.Std Sampled

def finish : Stmt := .seq (.call 0 10 [.reg 0]) (.ret (.reg 0))

def entry : Stmt := .seq setup (.seq regs.fill finish)

def prog : Program :=
  ⟨[entry, msort 2 3 1, Rank.mergeBy 5, copy, Rank.fill 5, .nop, .nop,
    Single.prepare 1 4 6,decodeRank,prepare,main 7 8 9]⟩

theorem resume : Resumes Perturb.prog prog := by
  refine ⟨Perturb.prog_det,?_,?_⟩
  · intro b hb
    simp only [Perturb.prog,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [main,msort,Rank.mergeBy,copy,Rank.fill,Single.prepare,decodeRank,prepare,
        forRange,forUp,Stmt.DirectCalls]
  · intro f hf b hb
    have hl : f < 10 := (List.getElem?_eq_some_iff.mp hb).choose
    have hf' : 1 ≤ f := Nat.pos_of_ne_zero hf
    interval_cases f <;> exact hb

variable {n m N R w : ℕ} (id : Fin m → Fin n) (weight : Bool) (ω : Bits)
  {E : Type*} [Fintype E] [DecidableEq E] (order : Fin m ≃ E)
  [NeZero R] (h : Nat.clog 2 R ≤ w) (q : Rank.Queries)

def input (N R : ℕ) := [n,m,N,R,weight.toNat] ++ indices id

@[simp] theorem input_length (N R : ℕ) : (input id weight N R).length = 5+m := by
  simp [input]; omega

omit [NeZero R] in
theorem setup_runs (he : 2 ^ Nat.clog 2 R = R) (pos : ℕ)
    (hs : (input id weight N R).length + m < 2^w) :
    let xs := input id weight N R
    ∃ z, RunsO (Rank.oracle q) w prog ω setup (startState [xs.length] (initMem xs) pos) ()
        .normal z () 9 ∧
      z.pos = pos ∧ z.mem = initMem xs ∧ regs.Inputs z R xs.length m := by
  let xs := input id weight N R
  let st := startState [xs.length] (initMem xs) pos
  let u := {st with regs := Function.update st.regs 1 R}
  let z := {u with regs := Function.update u.regs 2 (xs.length+m)}
  have hw : 3 < 2^w := by rw [input_length] at hs; omega
  have h3 : st.mem 3 = R := by simp [st,startState,initMem,xs,input]
  have h1 : u.mem 1 = m := by simp [u,st,startState,initMem,xs,input]
  have hv : u.regs 0 = xs.length := by simp [u,st,startState]
  have hr : Runs w prog ω setup st .normal z 9 := by
    refine runs_seq_iff.mpr (.inr ⟨u,3,5,?_,?_,rfl⟩)
    · exact runs_assign_iff.mpr ⟨R,by simp [Expr.eval,hw,h3],rfl,rfl,rfl⟩
    · exact runs_assign_iff.mpr ⟨xs.length+m,by
        simp [Expr.eval,BinOp.eval,h1,hv,show 1 < 2^w by omega,
          show xs.length+m < 2^w from hs],rfl,rfl,rfl⟩
  refine ⟨z,?_,rfl,rfl,by simp [SampleRegs.Inputs,regs,z,he,u,st,startState,xs]⟩
  exact (runsO_iff_runs_of_allCalls rfl (fun _ hg => by
    simp [setup,Stmt.DirectCalls] at hg)).mpr ⟨hr,rfl⟩

omit [NeZero R] in
theorem filled_memory {u z : State} {x : Fin m → Fin R}
    (hu : u.mem = initMem (input id weight N R))
    (hp : regs.Post u z (input id weight N R).length (m*w) x)
    (hd : ListAt z.mem (input id weight N R).length (draws x)) :
    z.regs 0 = (Perturb.input id x weight N).length ∧
    z.mem = initMem (Perturb.input id x weight N) := by
  let xs := input id weight N R
  let ys := Perturb.input id x weight N
  have ht : ys = xs ++ draws x := rfl
  have hlen : ys.length = xs.length + m := by rw [ht,List.length_append,draws_length]
  have hl : ListAt z.mem 0 ys := by
    rw [ht,listAt_append,zero_add]
    refine ⟨?_,hd⟩
    intro i hi
    rw [hp.2.2.2.2 _ (.inl (by rwa [zero_add])),hu]
    exact listAt_initMem xs i hi
  refine ⟨hp.2.1.trans hlen.symm,?_⟩
  change z.mem = initMem ys
  funext j
  by_cases hj : j < ys.length
  · simpa only [zero_add] using (hl j hj).trans (listAt_initMem ys j hj).symm
  · have hj' : xs.length + m ≤ j := by omega
    rw [hp.2.2.2.2 _ (.inr hj'),hu,zeroFrom_initMem ys j (by omega)]
    exact zeroFrom_initMem xs j (by omega)

theorem entry_runs (he : 2 ^ Nat.clog 2 R = R) (pos : ℕ)
    (hs : (input id weight N R).length + m < 2^w) {ys : List ℕ} {k : ℕ}
    (hr : RunsToO (Rank.oracle q) w Perturb.prog ()
      (Perturb.input id (sample order h (skipBits pos ω) ∘ order) weight N) ω ys () k) :
    let xs := input id weight N R
    ∃ z, RunsO (Rank.oracle q) w prog ω entry (startState [xs.length] (initMem xs) pos) ()
        (.returned (z.regs 0)) z () (k+34*m+18) ∧
      ys = (List.range (z.regs 0)).map z.mem ∧ z.pos = pos + m*w := by
  obtain ⟨u,hstart,hu,hm,hp⟩ := setup_runs id weight ω q he pos hs
  have hw : 1 < 2^w := by rw [input_length] at hs; omega
  obtain ⟨v,hv,hpost,hd⟩ := fill order h ω he regs prog hw hp hs
  have hfill : RunsO (Rank.oracle q) w prog ω regs.fill u () .normal v () (34*m+4) :=
    (runsO_iff_runs_of_allCalls rfl (fun _ hg => by
      simp [SampleRegs.fill,SampleRegs.body,sampleRange,rangeLoop,Stmt.DirectCalls] at hg)).mpr
        ⟨hv,rfl⟩
  rw [hu] at hpost hd
  obtain ⟨hreg,hmem⟩ := filled_memory id weight hm hpost hd
  obtain ⟨z,hz,hpos,hys⟩ := resume.call (f := 10) rfl rfl rfl hr hreg hmem
  have hfin : RunsO (Rank.oracle q) w prog ω finish v () (.returned (z.regs 0)) z () (k+2+1) :=
    runsO_seq_iff.mpr (.inr ⟨z,(),k,2,hz,runsO_ret_iff.mpr ⟨z.regs 0,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩)
  refine ⟨z,?_,hys,by rw [hpos,hpost.1,hu]⟩
  exact runsO_seq_iff.mpr (.inr ⟨u,(),9,34*m+4+(k+2+1)+1,hstart,
    runsO_seq_iff.mpr (.inr ⟨v,(),_,_,hfill,hfin,rfl⟩),by omega⟩)


theorem run_with_sample (he : 2 ^ Nat.clog 2 R = R)
    (hs : (input id weight N R).length + m < 2^w) {ys : List ℕ} {k : ℕ}
    (hr : RunsToO (Rank.oracle q) w Perturb.prog ()
      (Perturb.input id (sample order h ω ∘ order) weight N) ω ys () k) :
    RunsToO (Rank.oracle q) w prog () (input id weight N R) ω ys () (k+34*m+20) := by
  have hz : skipBits 0 ω = ω := by funext i; simp [skipBits]
  obtain ⟨z,hz',hy,_⟩ := entry_runs id weight ω order h q he 0 hs
    (ys := ys) (k := k) (by rwa [hz])
  have hlen : (input id weight N R).length < 2^w := (Nat.le_add_right _ _).trans_lt hs
  have hO : (Rank.oracle q).call 0 = none := rfl
  apply runsToO_iff_exists_runsO.mpr
  refine ⟨.normal,{z with regs := Function.update (fun _ => 0) 0 (z.regs 0)},
    (runsO_call_proc_iff hO).mpr
      ⟨[(input id weight N R).length],entry,.returned (z.regs 0),z,_,by
        simp only [evalArgsOut,Expr.evalOut,ite_eq_left hlen],rfl,hz',rfl,rfl,by
        simp only [argsSize,Expr.size]; omega⟩,?_,?_⟩
  · simp [Rank.oracle]
  · simpa only [Function.update_self] using hy

variable (a : Fin n → ℤ) (b : ℕ)

local instance (N b : ℕ) : NeZero (perturbRange N b) :=
  ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

def Result (hN : 2 ≤ N) : Prop :=
  let w := width N b 1
  let x := sample order (sampler_fits hN (le_refl w)) ω ∘ order
  let xs := input id weight N (perturbRange N b)
  let ys := Perturb.output a id x weight N
  ∃ t log,
    RunsToO (Rank.oracle q) w prog () xs ω ys () t ∧
    RunsToO (Rank.oracle q).withLog w prog ((),[]) xs ω ys ((),log) t ∧
    log.length ≤ t ∧ t ≤ 1800*(N+1)*(Nat.log 2 N+1)+34*m+20

theorem runs (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (hr : Ranked q a id (sample order (sampler_fits hN (le_refl (width N b 1))) ω ∘ order)
      weight ω) : Result id weight ω order q a b hN := by
  let w := width N b 1
  let x := sample order (sampler_fits hN (le_refl w)) ω ∘ order
  obtain ⟨hs,_⟩ := program_fits id x weight hN hn hm (le_refl w)
  have hlen : (input id weight N (perturbRange N b)).length + m < 2^w := by
    rw [input_length]
    rw [Perturb.input_length] at hs
    omega
  obtain ⟨t,_,ht,_,_,hc⟩ := hr
  have hrun := run_with_sample id weight ω order (sampler_fits hN (le_refl w)) q
    (dyadic N b) hlen ht
  obtain ⟨log,hlog,hl⟩ := Rank.log_runsTo hrun
  exact ⟨_,log,hrun,hlog,hl,by omega⟩

variable {D : Type*} [Fintype D] (f : Fin n ≃ D) (u : D → ℝ)

theorem real_weights (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) :
    Result id true ω order (Rank.weights f u) (weightScore u ∘ f) b hN :=
  runs id true ω order _ _ b hN hn hm (Perturb.real_weights id _ ω f u hN hn hm)

theorem real_costs (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) :
    Result id false ω order (Rank.costs f u) (costScore u ∘ f) b hN :=
  runs id false ω order _ _ b hN hn hm (Perturb.real_costs id _ ω f u hN hn hm)

end GraphicMI.Ram.Perturb.RankSample
