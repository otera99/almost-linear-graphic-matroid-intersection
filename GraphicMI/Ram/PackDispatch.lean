module

public import GraphicMI.Ram.PackLift

/-! A single program for one forest and general packing. The header
selects the direct branch or the comparison and integer stages. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare

open WordRAM Rank

def single := Single.Raw.main 14 15 16 7 8 10 9

def dispatch (entry : Stmt) : Stmt :=
  .cond (.load (.const 0)) (.seq (.call 0 20 [.reg 0]) entry) single

def prog (entry : Stmt) (code : List Stmt) : Program :=
  ⟨[dispatch entry] ++ (front.procs.tail ++ (entry :: code))⟩

theorem prog_link (entry code) : linked (prog entry code) :=
  Program.hasAt_append_mid [dispatch entry] front.procs.tail _

theorem prog_suffix (entry code) : (prog entry code).HasAt 21 (entry :: code) :=
  Program.hasAt_append_right (l₁ := [dispatch entry])
    (Program.hasAt_append_right (l₁ := front.procs.tail) (Program.hasAt_self _))

variable {W m n N b A k t : ℕ} {entry : Stmt} {code : List Stmt}
    {p : Program} {ω : Bits} {z : State} {xs ys : List ℕ} (q : Queries)

def Executed (W : ℕ) (p : Program) (xs : List ℕ) (ω : Bits) (ys : List ℕ)
    (t comparisons : ℕ) :=
  RunsToO (oracle q) W p () xs ω ys () t ∧
  ∃ L, RunsToO (oracle q).withLog W p ((),[]) xs ω ys ((),L) t ∧ L.length ≤ comparisons

theorem entry_runs {σ : Type} {O : Oracle σ} {ds ds' : σ}
    (hzero : O.call 0 = none) (hpriv : O.isPriv = fun _ => false)
    (hs : xs.length < 2^W) (hp : p.procs[0]? = some entry)
    (h : RunsO O W p ω entry (start xs) ds (.returned ys.length) z ds' t)
    (hout : ListAt z.mem 0 ys) :
    RunsToO O W p ds xs ω ys ds' (t+2) := by
  apply runsToO_iff_exists_runsO.mpr
  refine ⟨.normal,{z with regs := Function.update (fun _ => 0) 0 ys.length},
    (runsO_call_proc_iff hzero).mpr ⟨[xs.length],entry,.returned ys.length,z,t,
      by simp [evalArgsOut,Expr.evalOut,hs],hp,h,rfl,rfl,?_⟩,?_,?_⟩
  · change t+2 = 1+t+1; omega
  · simp [hpriv]
  · simp only [Function.update_self]
    refine List.ext_getElem (by simp) fun i hi hj => ?_
    simp only [List.getElem_map,List.getElem_range]
    simpa using (hout i hi).symm

theorem dispatch_run {σ : Type} (ha : (start xs).mem 0 ≠ 0)
    {u : State} {ds ds' : σ} {O : Oracle σ} {l s : ℕ}
    (hpriv : O.isPriv = fun _ => false)
    (hr : RunsO O W p ω (.call 0 20 [.reg 0]) (start xs) ds .normal u ds' s)
    (hb : RunsO O W p ω entry u ds' (.returned l) z ds' t) :
    RunsO O W p ω (dispatch entry) (start xs) ds (.returned l) z ds' (s+t+4) := by
  refine runsO_cond_iff.mpr ⟨(start xs).mem 0,s+t+1,?_,?_,?_⟩
  · rw [hpriv,Expr.evalOut_false]
    simp [Expr.eval]
  · rw [ite_eq_right ha]
    exact runsO_seq_iff.mpr (.inr ⟨_,_,_,_,hr,hb,rfl⟩)
  · change _ = 2+(s+t+1)+1; omega

variable (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (weight : Bool)

/-- Comparisons are all charged to the deterministic prefix, even if
there are many rejected attempts in the suffix. -/
theorem compose (hq : Total q) (he : Perturb.Encodes a (scores q m) weight)
    (hm : 0 < m) (hs : 6+4*m < 2^W)
    (ha : ∀ i, (a i).natAbs < 2^W)
    (hw : ∀ v ∈ input G weight N b A k, v < 2^W)
    (hr : Runs W (Padded.program 21 (entry :: code)) ω entry
      (start (integer G a weight N b A k)) (.returned ys.length) z t)
    (hout : ListAt z.mem 0 ys) :
    ∃ r, Executed q W (prog entry code) (input G weight N b A k) ω ys r (time m+2) ∧
      r ≤ t + (time m+8) := by
  obtain ⟨s,hprep,hcost⟩ := prep_runs (ω := ω) q G a weight hq he
    (prog_link entry code) hs ha hw
  obtain ⟨L,hlog,hL⟩ := log_run hprep []
  obtain ⟨hbody,hlogged⟩ := no_comparison q (prog_suffix entry code) hr
  have hx : (start (input G weight N b A k)).mem 0 ≠ 0 := by
    simpa [start,startState,initMem,input] using hm.ne'
  have hlen : (input G weight N b A k).length < 2^W := by rw [input_length]; omega
  have hn : (oracle q).withLog.call 0 = none := by simp [Oracle.withLog,oracle]
  refine ⟨s+t+4+2,⟨entry_runs rfl rfl hlen rfl (dispatch_run hx rfl hprep hbody) hout,
    L,entry_runs hn rfl hlen rfl (dispatch_run hx rfl hlog (hlogged L)) hout,?_⟩,by omega⟩
  simpa using hL.trans (show ([] : List (ℕ × List ℕ)).length + s ≤ time m+2 by simpa)

end GraphicMI.Ram.PackCompare
