/-
The entry proof specializes WordRAM/Sep/OracleSpec.lean from
https://github.com/mahdi-jfri/WordRam at revision
d9587a3f2aaec7e28160e92cfd52fce0f5764766 to the fixed input and
linear workspace below. Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.RankMain

/-! The actual comparison-oracle RAM run on the identity array. -/

@[expose] public section

namespace GraphicMI.Ram.Rank

open WordRAM WordRAM.Sep WordRAM.Std

variable (q : Queries) (m : ℕ)

theorem runs (hq : Total q) {w : ℕ} (hw : 2 < 2 ^ w) (hm : m+m < 2 ^ w) (ω : ℕ → Bool) :
    ∃ t, RunsToO (oracle q) w prog () (List.range m) ω (scores q m) () t ∧
      t ≤ budget m + 2 := by
  let input := List.range m
  have he : input.length = m := List.length_range
  have hO : (oracle q).call 0 = none := rfl
  have h := main_meets q m hq hw
  simp only [OMeets, hO] at h
  obtain ⟨body, hp, ht⟩ := h
  have hmem : ∀ i, initMem input i < 2 ^ w := by
    intro i
    by_cases hi : i < input.length
    · have hlt : input[i] < m := List.mem_range.mp (List.getElem_mem hi)
      rw [initMem, List.getD_eq_getElem _ _ hi]
      omega
    · rw [zeroFrom_initMem input i (by omega)]
      omega
  have hh : ListAt (initMem input) 0 (input ++ List.replicate m 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨heap, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hh
    (by rw [List.length_append, List.length_replicate]; omega)
  rw [Assn.list_append, zero_add, he] at hl
  have hpre : (⌜argRegs [m] = argRegs [m] ∧ True⌝ *
      (mainSpec q m).pre () [m] ()) heap (budget m) :=
    Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial⟩, Assn.pure_credits_apply.mpr
      ⟨rfl, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st, ds, k, _, hr, ⟨_, post⟩, hst, _, _, _, _, hk⟩ :=
    (ht () [m] ()).runs (fun _ _ _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [m] (initMem input) 0) hpre hin (fun a v ha => ⟨hok a v ha, rfl⟩)
      (wordsOk_startState (by simp; omega) hmem) ω
  obtain ⟨_, _, _, _, hd, rfl, _, hout, _⟩ := post
  obtain ⟨hv, hs⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st.mem 0 (scores q m) := Assn.listAt_of_list hs ((Heap.in_union hd).mp hst).1
  change o.value = m at hv
  have hlen : (scores q m).length = m := List.length_ofFn
  refine ⟨argsSize [.const input.length] + k + 1, ?_, by simp only [argsSize, Expr.size]; omega⟩
  apply runsToO_iff_exists_runsO.mpr
  refine ⟨.normal, { st with regs := Function.update (fun _ => 0) 0 o.value },
    (runsO_call_proc_iff hO).mpr ⟨[m], body, o, st, k,
      by simp only [evalArgsOut, Expr.evalOut, List.length_range,
           ite_eq_left (show m < 2^w from by omega)], hp, hr, rfl, rfl, rfl⟩,
    ?_, ?_⟩
  · simp [oracle]
  · simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv, hlen]) fun i hi hj => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using (hat i hi).symm

theorem runs_wordSize (hq : Total q) (ω : ℕ → Bool) :
    ∃ t, RunsToO (oracle q) (wordSize 2 (List.range m)) prog () (List.range m) ω
      (scores q m) () t ∧ t ≤ 281 * m * Nat.clog 2 m + 672*m + 403 := by
  have hs := pow_lt_two_pow_wordSize (c := 2) (by decide) (List.range m)
  rw [List.length_range] at hs
  have hh := (Nat.pow_le_pow_left (show m + 2 ≤ m + (List.range m).foldr max 0 + 2 by omega)
    2).trans_lt hs
  have h₂ : 2 ≤ (m+2)^2 := (show 2 ≤ m + 2 by omega).trans
    (Nat.le_self_pow (by decide) _)
  obtain ⟨t, hr, ht⟩ := runs q m hq (w := wordSize 2 (List.range m))
    (h₂.trans_lt hh) (lt_of_le_of_lt (by nlinarith) hh) ω
  refine ⟨t, hr, ht.trans_eq ?_⟩
  unfold budget msortCost
  ring

end GraphicMI.Ram.Rank
