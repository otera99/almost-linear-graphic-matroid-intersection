/-
Adapts WordRAM/Entry.lean from https://github.com/mahdi-jfri/WordRam at
revision d9587a3f2aaec7e28160e92cfd52fce0f5764766 and this project's
Entry.lean. Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.Entry

/-! Permit empty output by using the value of the entry outcome directly. -/

@[expose] public section

namespace GraphicMI.Ram
open WordRAM WordRAM.Sep

theorem runsTo_any_output {w : ℕ} {p : Program} {input out : List ℕ} {extra T : ℕ}
    (hp : Meets w p 0 (inputSpec input extra out T))
    (hlen : input.length < 2^w) (hs : input.length + extra ≤ 2 ^ w)
    (hw : ∀ x ∈ input, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ t, RunsTo w p input ω out t ∧ t ≤ T + 2 := by
  have hm : ∀ a, initMem input a < 2 ^ w := by
    intro a
    by_cases ha : a < input.length
    · simpa [initMem, List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
    · rw [zeroFrom_initMem input a (by omega)]
      omega
  have hh : ListAt (initMem input) 0 (input ++ List.replicate extra 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨heap, hlist, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hh (by simp; omega)
  have pre : (inputSpec input extra out T).pre () [input.length] heap T :=
    Assn.pure_credits_apply.mpr ⟨rfl, by rw [sub_self]; exact hlist⟩
  have contract := hp.meetsContract
    (fun _ _ _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)) () heap T
  obtain ⟨body, hbody, o, st, cost, hrun, ⟨⟨_, _, post, hst⟩, _⟩, hcost⟩ :=
    contract [input.length] (initMem input) 0 ω (by simp; omega) ⟨pre, hin, hok, hm⟩
  obtain ⟨_, _, _, _, hd, rfl, _, hc, _⟩ := post
  obtain ⟨hv, hout⟩ := Assn.pure_mul_apply.mp hc
  have hcells : ListAt st.mem 0 out := Assn.listAt_of_list hout ((Heap.in_union hd).mp hst).1
  change cost ≤ (T : ℤ).toNat at hcost
  change o.value = out.length at hv
  refine ⟨cost+2, runsTo_iff_exists_runs.mpr ⟨.normal, {st with
    regs := Function.update (fun _ => 0) 0 o.value},
    runs_call_iff.mpr ⟨[input.length],body,o,st,cost,by simp [evalArgs,Expr.eval,hlen],
      hbody,hrun,rfl,rfl,by simp [argsSize]; omega⟩, ?_⟩, by omega⟩
  simp only [Function.update_self]
  refine List.ext_getElem (by simp [hv]) fun i hi hj => ?_
  simp only [List.getElem_map,List.getElem_range]
  simpa using hcells i hj

end GraphicMI.Ram
