module

public import WordRAM.Sep.Adequacy
public import WordRAM.Sep.Layout
public import WordRAM.Entry

/-!
# Entry point for procedures with a specified input format

This variant of WordRAM's entry specification gives the procedure exactly
`extra` zero cells following the encoded input. In particular this space
can be bounded independently of the word size.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Sep

def inputSpec (input : List ℕ) (extra : ℕ) (out : List ℕ) (T : ℕ) : Spec Unit where
  pre _ args := ⌜args = [input.length]⌝ * $ (T : ℤ) *
    Assn.list 0 (input ++ List.replicate extra 0)
  post _ _ v := ⌜v = out.length⌝ * Assn.list 0 out

theorem runsTo_inputSpec_le {w : ℕ} {p : Program} {input out : List ℕ} {extra T : ℕ}
    (hp : Meets w p 0 (inputSpec input extra out T))
    (hlen : input.length < 2^w) (hs : input.length + extra ≤ 2 ^ w)
    (hw : ∀ x ∈ input, x < 2 ^ w) (ho : 0 < out.length) (ω : ℕ → Bool) :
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
  have hret : o = .returned out.length := by
    change o.value = out.length at hv
    cases o <;> simp [Outcome.value] at hv ⊢ <;> omega
  subst o
  change cost ≤ (T : ℤ).toNat at hcost
  exact ⟨cost + 2, runsTo_of_entry hbody (by omega) hrun rfl hcells, by omega⟩

theorem runsTo_inputSpec {w : ℕ} {p : Program} {input out : List ℕ} {extra T : ℕ}
    (hp : Meets w p 0 (inputSpec input extra out T))
    (hs : input.length + extra < 2 ^ w)
    (hw : ∀ x ∈ input, x < 2 ^ w) (ho : 0 < out.length) (ω : ℕ → Bool) :
    ∃ t, RunsTo w p input ω out t ∧ t ≤ T + 2 :=
  runsTo_inputSpec_le hp (by omega) hs.le hw ho ω

end GraphicMI.Ram
