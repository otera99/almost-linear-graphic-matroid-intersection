module

public import GraphicMI.Ram.Exchange
public import GraphicMI.Ram.Entry

/-! Full comparison-free program for a unit exchange and its invariants. -/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Std WordRAM.Sep Gates Euler

wram_def main (swap : ℕ) (len) {
  m := mem[0]
  d := mem[1]
  bound := mem[2]
  cls := mem[3]
  flow := 4+6*m
  z := swap(m,bound,cls,4,4+m,4+2*m,4+3*m,4+4*m,4+5*m,flow,flow+d,flow+2*d,flow+3*d,len,len+m)
  return len
}

def program : Program :=
  ⟨[main 1,update 2 3 4 5,select,clearRows 6,addRows,fill,readRow 7,follow]⟩

theorem program_det : program.IsDeterministic := by
  intro s hs
  simp only [program,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {V E D O R : Type*} {G : LGraph V E} {N : Gates E O D} {m d w K M : ℕ}
  (idx : E ≃ Fin m) (gd : D ≃ Fin d) {H : N.Realization G}
  (f : Arc E O D → ℕ) (bound : ℕ) (u : Vector Bool m) (active : E → Bool)
  [DecidableEq E] {T F : Finset E} (L : Layout R H T K) (j : Fin K)

def input :=
  [m,d,bound,j.val] ++ bitList idx active ++ table idx (connector f) ++
    tags idx L false ++ tags idx L true ++ entries idx gd N false ++ entries idx gd N true ++
    table gd (exitFlow f) ++ parent gd N ++ labels idx gd H ++ mask idx u

@[simp] theorem input_length : (input idx gd f bound u active L j).length = 4+7*m+3*d := by
  simp [input,entries,tags,parent,labels]; omega

theorem heap :
    let flow := 4+6*m
    Assn.list 0 (input idx gd f bound u active L j) =
      Assn.list 0 [m,d,bound,j.val] *
      data idx gd f active L 4 (4+m) (4+2*m) (4+3*m) (4+4*m) (4+5*m) flow (flow+d) (flow+2*d) *
      Assn.list (flow+3*d) (mask idx u) := by
  have ht (b) : (tags idx L b).length = m := table_length _ _
  have he (b) : (entries idx gd N b).length = m := table_length _ _
  have hp : (parent gd N).length = d := table_length _ _
  have hl : (labels idx gd H).length = d := table_length _ _
  simp only [input,data,Assn.list_append,List.length_append,show [m,d,bound,j.val].length = 4 by rfl,
    bitList_length,table_length,ht,he,hp,hl,zero_add,mul_assoc]
  ring_nf

theorem heap_work :
    let xs := input idx gd f bound u active L j
    Assn.list 0 (xs ++ List.replicate (m+m) 0) =
      Assn.list 0 xs * Assn.list xs.length (List.replicate m 0) *
        Assn.list (xs.length+m) (List.replicate m 0) := by
  simp only [List.replicate_add,Assn.list_append,zero_add,List.length_replicate,mul_assoc]

def output := input idx gd f bound (L.maskUpdate idx u active bound f j).1 active L j

set_option maxHeartbeats 2200000 in
theorem main_meets (hs : 4+9*m+3*d < 2^w) :
    Meets w program 0 (inputSpec (input idx gd f bound u active L j) (m+m)
      (output idx gd f bound u active L j) (time m (L.maskUpdate idx u active bound f j).2+120)) := by
  have hw3 : 3 ≤ w := by
    by_contra! hw
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 2 by omega)
    omega
  have hbig := Nat.pow_le_pow_right (by decide : 0 < 2) hw3
  have hp : program.procs[0]? = some (main 1) := rfl
  have hx := input_length idx gd f bound u active L j
  have hy : (output idx gd f bound u active L j).length = 4+7*m+3*d := input_length ..
  have h := update_meets idx gd f bound u active L j (p := program) (u₀ := 1) (u₁ := 2) (u₂ := 3)
    (u₃ := 4) (u₄ := 5) (u₅ := 6) (u₆ := 7) rfl rfl rfl rfl rfl rfl rfl (by omega : 2 < 2^w)
  sep_enter
  sep_apply heap_work idx gd f bound u active L j
  sep_apply heap idx gd f bound u active L j
  iterate 5 sep_step
  subst m_1 d_1 bound_1 cls flow
  sep_step from ()
  sep_apply (heap idx gd f bound (L.maskUpdate idx u active bound f j).1 active L j).symm
  sep_run

theorem runs (ω : ℕ → Bool) :
    let xs := input idx gd f bound u active L j
    ∃ t, RunsTo (wordSize 2 xs) program xs ω (output idx gd f bound u active L j) t ∧
      t ≤ time m (L.maskUpdate idx u active bound f j).2+122 := by
  let xs := input idx gd f bound u active L j
  have hw := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) xs
  have hx : xs.length = 4+7*m+3*d := input_length ..
  have hs : 4+9*m+3*d < 2^wordSize 2 xs := by
    apply lt_of_le_of_lt _ hw
    let x := xs.length + xs.foldr max 0 + 2
    have h2 : 2 ≤ x := by unfold x; omega
    exact le_trans (show 4+9*m+3*d ≤ 2*x by unfold x; omega)
      (by rw [pow_two]; exact Nat.mul_le_mul_right _ h2)
  have hl : xs.length+(m+m) < 2^wordSize 2 xs := by omega
  exact runsTo_inputSpec (main_meets idx gd f bound u active L j hs) hl
    (fun _ h => lt_two_pow_wordSize_of_mem (by decide) h)
    (by rw [output,input_length]; omega) ω

variable [Fintype E] [Fintype D] [Fintype O] [DecidableEq O] [DecidableEq D]

theorem unit (hu : ExchangeMask.support idx u = T)
    (ha : ∀ e, active e = true ↔ e ∈ F) (hT : G.SpanningForest T)
    (hf : (N.network 1 M).Routes F f) (hb : Fintype.card D ≤ bound) (ω : ℕ → Bool) :
    let xs := input idx gd f bound u active L j
    let y := (L.maskUpdate idx u active bound f j).1
    (∃ t, RunsTo (wordSize 2 xs) program xs ω (input idx gd f bound y active L j) t ∧
      t ≤ 260*m+50*d+342) ∧
    G.SpanningForest (ExchangeMask.support idx y) ∧
    ExchangeMask.support idx y = exchanged T (exchangeClass F (L.rowTag f) j)
      (fun e => (H.row bound f e).1) := by
  obtain ⟨t,hr,ht⟩ := runs idx gd f bound u active L j ω
  obtain ⟨hs,hc⟩ := (L.maskUpdate_correct hu ha hT hf hb (Nat.zero_lt_of_lt j.isLt)).1 j
  rw [Fintype.card_congr gd,Fintype.card_fin] at hc
  exact ⟨⟨t,hr,by unfold time at ht; omega⟩,hs,(L.maskUpdate_spec hu ha hf hb j).1⟩

end GraphicMI.Ram.Exchange
