/-
The oracle entry proof follows RankRuns.lean in this project and
WordRAM/Sep/OracleSpec.lean from https://github.com/mahdi-jfri/WordRam
at revision d9587a3f2aaec7e28160e92cfd52fce0f5764766.
Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.SingleRawMain

/-! Word width, runtime and actual comparison logs for the combined algorithm. -/

@[expose] public section

namespace GraphicMI.Ram.Single.Raw
open Rank WordRAM WordRAM.Sep WordRAM.Std

variable {n m : ℕ} (q : Queries) (key : Fin (m+m) → ℕ)
  (H : LGraph (Fin n) (Fin m))

theorem runs (hq : Total q) (hc : Compact.compacted key = srcCells H ++ dstCells H)
    (hn : (Compact.names key).card = n) (ω : ℕ → Bool) :
    let xs := Compact.input key
    ∃ t, RunsToO (oracle q) (wordSize 2 xs) prog () xs ω (result q H) () t ∧
      t ≤ cost n m + 2 := by
  let input := Compact.input key
  let w := wordSize 2 input
  have hpw := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) input
  have hm : input.length + extra n m < 2 ^ w := by
    have hx : m ≤ input.foldr max 0 := by simp [input,Compact.input]
    have he : input.length = 2+(m+m) := Compact.input_length key
    have hl : n ≤ m+m := hn ▸ Compact.card_le key
    have hm' : 3*m+4 ≤ input.length + input.foldr max 0 + 2 := by omega
    refine lt_of_le_of_lt ?_ ((Nat.pow_le_pow_left hm' 2).trans_lt hpw)
    unfold extra Compact.extra Single.extra
    nlinarith
  have hO : (oracle q).call 0 = none := rfl
  have h := main_meets q key H hq hc hn hm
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
      (mainSpec q key H).pre () [input.length] ()) heap (cost n m) :=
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
        have hlen : (Compact.input key).length < 2^wordSize 2 (Compact.input key) :=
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
    cost n m + 2 ≤ 9500 * (m+1) * (Nat.log 2 (m+2) + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hp : m+m ≤ 2^(Nat.log 2 (m+2)+1+1) := by rw [pow_succ]; omega
  have hc : Nat.clog 2 (m+m) ≤ Nat.log 2 (m+2)+2 := Nat.clog_le_of_le_pow hp
  have ht : Compact.cost (m+m) ≤ 8000 * (m+1) * (Nat.log 2 (m+2) + 1) := by
    unfold Compact.cost msortCost
    nlinarith [Nat.mul_le_mul_left m hc]
  unfold cost
  nlinarith [Single.cost_le hn]

def Computes (d : ℕ) (ω : ℕ → Bool) (S : Finset (Fin m)) : Prop :=
  let xs := Compact.input key
  let w := wordSize 2 xs
  let out := [(Compact.names key).card,m] ++ Restrict.bitmap S
  w ≤ 2 * ((d+3) * (Nat.log 2 (m+2)+1)+1) ∧
    ∃ t log, RunsToO (oracle q) w prog () xs ω out () t ∧
      RunsToO (oracle q).withLog w prog ((),[]) xs ω out ((),log) t ∧
      log.length ≤ t ∧ t ≤ 9500 * (m+1) * (Nat.log 2 (m+2)+1)

theorem computes (hq : Total q) (hc : Compact.compacted key = srcCells H ++ dstCells H)
    (hn : (Compact.names key).card = n) {d : ℕ} (hkey : ∀ i, key i ≤ (m+2)^d)
    (ω : ℕ → Bool) :
    Computes q key d ω (chosen q H) := by
  obtain ⟨t,hr,ht⟩ := runs q key H hq hc hn ω
  obtain ⟨log,hl,hc⟩ := log_runsTo hr
  have hn' : n ≤ 2*m := hn.symm.trans_le ((Compact.card_le key).trans_eq (two_mul m).symm)
  unfold Computes
  rw [hn]
  exact ⟨Compact.bits key hkey,t,log,hr,hl,hc,ht.trans (cost_le hn')⟩

end GraphicMI.Ram.Single.Raw
