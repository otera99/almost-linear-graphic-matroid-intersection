/-
The oracle entry proof follows RankRuns.lean in this project and
WordRAM/Sep/OracleSpec.lean from https://github.com/mahdi-jfri/WordRam
at revision d9587a3f2aaec7e28160e92cfd52fce0f5764766.
Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.SingleMain

/-! Word width, runtime and actual comparison logs for the combined algorithm. -/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank WordRAM WordRAM.Sep WordRAM.Std

variable {n m : ℕ} (q : Queries) (H : LGraph (Fin n) (Fin m))

theorem runs (hq : Total q) (ω : ℕ → Bool) :
    let w := wordSize 2 (encode H)
    ∃ t, RunsToO (oracle q) w prog () (encode H) ω (result q H) () t ∧
      t ≤ cost n m + 2 := by
  let input := encode H
  let w := wordSize 2 input
  have hpw := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) input
  have hm : input.length + extra n m < 2 ^ w := by
    have hn : n ≤ input.foldr max 0 := by simp [input,encode]
    have he : input.length = 2+m+m := encode_length H
    refine lt_of_le_of_lt ?_ hpw
    unfold extra
    nlinarith
  have hO : (oracle q).call 0 = none := rfl
  have h := main_meets q H hq hm
  simp only [OMeets,hO] at h
  obtain ⟨body,hp,ht⟩ := h
  have hmem : ∀ i, initMem input i < 2 ^ w := by
    intro i
    by_cases hi : i < input.length
    · rw [initMem, List.getD_eq_getElem _ _ hi]
      exact lt_two_pow_wordSize_of_mem (by decide) (List.getElem_mem _)
    · rw [zeroFrom_initMem input i (by omega)]
      omega
  have hh : ListAt (initMem input) 0 (input ++ List.replicate (extra n m) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨heap,hl,hin,hok⟩ := Assn.exists_list_of_listAt (w := w) hh
    (by rw [List.length_append,List.length_replicate]; omega)
  have hpre : (⌜argRegs [input.length] = argRegs [input.length] ∧ True⌝ *
      (mainSpec q H).pre () [input.length] ()) heap (cost n m) :=
    Assn.pure_mul_apply.mpr ⟨⟨rfl,trivial⟩,Assn.pure_credits_apply.mpr
      ⟨rfl,by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o,st,ds,k,_,hr,⟨_,post⟩,hst,_,_,_,_,hk⟩ :=
    (ht () [input.length] ()).runs (fun _ _ _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre hin (fun a v ha => ⟨hok a v ha,rfl⟩)
      (wordsOk_startState (by simp; omega) hmem) ω
  obtain ⟨_,_,_,_,hd,rfl,_,hout,_⟩ := post
  obtain ⟨hv,hs⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st.mem 0 (result q H) := Assn.listAt_of_list hs ((Heap.in_union hd).mp hst).1
  change o.value = (result q H).length at hv
  refine ⟨argsSize [.const input.length] + k + 1,?_,by simp only [argsSize,Expr.size]; omega⟩
  apply runsToO_iff_exists_runsO.mpr
  refine ⟨.normal,{st with regs := Function.update (fun _ => 0) 0 o.value},
    (runsO_call_proc_iff hO).mpr ⟨[input.length],body,o,st,k,
      by
        have hlen : (encode H).length < 2^wordSize 2 (encode H) :=
          (Nat.le_add_right input.length _).trans_lt hm
        simp only [evalArgsOut,Expr.evalOut,ite_eq_left hlen]
        rfl,
      hp,hr,rfl,rfl,rfl⟩,?_,?_⟩
  · simp [oracle]
  · simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi hj => ?_
    simp only [List.getElem_map,List.getElem_range]
    simpa using (hat i hi).symm

theorem cost_le (hn : n ≤ 2*m) :
    cost n m + 2 ≤ 1500 * (m+1) * (Nat.log 2 (m+2) + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hc : Nat.clog 2 m ≤ Nat.log 2 (m+2)+1 := Nat.clog_le_of_le_pow (by omega)
  have hl : Nat.log 2 n ≤ Nat.log 2 (m+2)+2 := by
    apply (Nat.log_mono_right (b := 2)
      (show n ≤ 2^(Nat.log 2 (m+2)+1+1) by rw [pow_succ]; omega)).trans_eq
    rw [Nat.log_pow (by decide)]
  unfold cost msortCost scanCost ufFindCost
  nlinarith [Nat.mul_le_mul_left m hc,Nat.mul_le_mul_left m hl]

theorem width (hn : n ≤ 2*m) :
    wordSize 2 (encode H) ≤ 2 * (Nat.log 2 (m+2)+4) := by
  have hmax : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2*m) → l.foldr max 0 ≤ 2*m := by
    intro l h
    induction l with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))
  have he := hmax (encode H) (by
    intro x hx
    simp [encode,srcCells,dstCells] at hx
    rcases hx with rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> omega)
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hs : (encode H).length + (encode H).foldr max 0 + 2 < 2^(Nat.log 2 (m+2)+4) := by
    rw [encode_length,show Nat.log 2 (m+2)+4 = Nat.log 2 (m+2)+1+3 by omega,pow_add]
    omega
  apply Nat.mul_le_mul_left
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hs)

def Computes (ω : ℕ → Bool) (S : Finset (Fin m)) : Prop :=
  let xs := encode H
  let w := wordSize 2 xs
  let out := [n,m] ++ Restrict.bitmap S
  w ≤ 2 * (Nat.log 2 (m+2)+4) ∧
    ∃ t log, RunsToO (oracle q) w prog () xs ω out () t ∧
      RunsToO (oracle q).withLog w prog ((),[]) xs ω out ((),log) t ∧
      log.length ≤ t ∧ t ≤ 1500 * (m+1) * (Nat.log 2 (m+2)+1)

theorem computes (hq : Total q) (hn : n ≤ 2*m) (ω : ℕ → Bool) :
    Computes q H ω (chosen q H) := by
  obtain ⟨t,hr,ht⟩ := runs q H hq ω
  obtain ⟨log,hl,hc⟩ := log_runsTo hr
  exact ⟨width H hn,t,log,hr,hl,hc,ht.trans (cost_le hn)⟩

end GraphicMI.Ram.Single
