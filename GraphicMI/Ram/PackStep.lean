module

public import GraphicMI.Ram.PackControl
public import GraphicMI.Ram.PackContract

/-! A recursive verified packing trial as a repeatable Word-RAM step. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup Fresh.Driver ColorPublisher PackCompare Sampling
open scoped ENNReal

variable {m n k W N b A j R t base last : ℕ} {G : LGraph (Fin n) (Fin m)}
    {a : Fin m → ℤ} {weight : Bool} {p : Program} {st : State}

def extra (m k : ℕ) := 100*(m+k) + 500

theorem flat_before : Flat (before G a (layout m base) W) := by
  unfold before input tail
  repeat' first | apply Flat.mul | apply Flat.list

theorem guard_input (Z : Option (G.Packed k)) :
    let x := layout m base
    after G a x W k Z last * (header m N b A k weight * Assn.free base (m+1)) =
      (Machine.packReceipt Fin.val (x.base+1) Z * (x.base ↦ Child.status Z) *
        Assn.free base (m+1)) *
      (Assn.list 0 (integer G a weight N b A k) * tail W last) := by
  rw [input_layout G a weight N b A k base]
  dsimp only [after]
  ac_rfl

theorem guard_owned (Z : Option (G.Packed k)) (base : ℕ) :
    let x := layout m base
    Flat (Machine.packReceipt Fin.val (x.base+1) Z * (x.base ↦ Child.status Z) *
        Assn.free base (m+1)) := by
  intro x
  rw [as_record]
  exact Flat.mul (Flat.mul (receipt_flat _ _ _) (Flat.cell _ _)) (Flat.free _ _)

theorem time_limit {u v : ℕ} {X : ℝ≥0∞}
    (hu : (u:ℝ≥0∞) ≤ X + ((t+argsSize innerArgs : ℕ):ℝ≥0∞))
    (hv : v ≤ argsSize guardArgs + (100*(m+k)+160)+1) :
    ((argsSize args + (u+(v+2+1)+1)+1 : ℕ):ℝ≥0∞) ≤ ((t+extra m k : ℕ):ℝ≥0∞) + X := by
  have hc : argsSize args + (u+(v+2+1)+1)+1 = u+(v+argsSize args+5) := by omega
  have h₁ : argsSize args + argsSize innerArgs + argsSize guardArgs ≤ 300 := by decide
  rw [hc,Nat.cast_add]
  refine (add_le_add_left hu _).trans ?_
  rw [add_assoc,←Nat.cast_add,add_comm X]
  exact add_le_add_left (Nat.cast_le.mpr (by unfold extra; omega)) _

variable {Rnd : Attempt (G.Packed k)} {bill : Cost}

set_option maxHeartbeats 1800000 in
theorem Trial.step (ht : Trial G a p 27 W N b A R k Rnd bill t)
    (hp : p.procs[23]? = some publishBody) (hg : p.HasAt 24 (guardCode 24))
    (hm : m ≤ N) (hk : k ≤ m) (hd : 4 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ W)
    (hxs : 6+4*m < 2^W) (weight : Bool) :
    Repeat.Step (integer G a weight N b A k) output len W N R 2 (t+extra m k) p call Rnd bill := by
  intro j st hj h q ω result hread
  let base := st.regs 1
  let x := layout m base
  let u := startState [m,k,base] st.mem st.pos
  obtain ⟨hfr,hroom⟩ := slot_room h.space hj hd hm hk hw
  have hbase : base+(m+1) < 2^W := by unfold base; omega
  obtain ⟨he,hi⟩ := eval hxs hbase h.cells rfl
  have hu : WordsOk W u := wordsOk_startState (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro i hh
    rcases hh with rfl | rfl | rfl <;> omega) h.words.2
  have ho := Raw.own_input h
  change Owned W Heap.empty (Assn.list 0 (integer G a weight N b A k) * tail W base) st at ho
  rw [alloc G a weight N b A k base hbase] at ho
  obtain ⟨_,hpre,join⟩ := ho.split flat_before
  have hinput : Owned W _ (before G a x W) u := hpre
  obtain ⟨v,r,last,hr,hcost,hvpos,hregs,hlo,hhi,hlast,hpost⟩ :=
    ht (ω := ω) (j := j+1) 3 hj hfr hu hi hinput hread
  have hv := join hpost
  rw [guard_input result] at hv
  obtain ⟨_,hguard,join'⟩ := hv.split (guard_owned result base)
  have hword := (hr.wordsOk hu).1
  obtain ⟨z,s,hz,hzpos,hzr,hs,hout⟩ :=
    publish_run ω result hg (by omega) (by omega) hroom hword
      (eval_guard hregs (by omega)) hguard 4
  have hret : z.regs 3 = last := by simp [hzr,hregs]
  let out := {z with regs := Function.update st.regs 3 last}
  have hzret : Runs W p ω (.ret (.reg 3)) z (.returned last) z 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hret],rfl,rfl,rfl⟩
  have hb : Runs W p ω publishBody u (.returned last) z (r+(s+2+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,hr,runs_seq_iff.mpr (.inr ⟨_,_,_,hz,hzret,rfl⟩),rfl⟩)
  have run : Runs W p ω call st .normal out (argsSize args + (r+(s+2+1)+1)+1) :=
    runs_call_iff.mpr ⟨_,_,_,_,_,he,hp,hb,rfl,rfl,rfl⟩
  have hmout := Raw.view (join' hout)
  have hmem : ListAt out.mem 0 (integer G a weight N b A k) := hmout.parts.2.parts.1.listAt
  have htzero : Raw.View (Assn.free last (2^W-last)) out := hmout.parts.2.parts.2
  have h₁ : out.regs 1 = base := by simp [out,base]
  have hflag : out.mem (out.regs 1) = Child.status result := by
    rw [h₁]
    exact hmout.parts.1.parts.1.parts.2.get
  have hlast' : base+(m+1) < last := hlo
  refine ⟨out,_,last,run,time_limit hcost hs,hzpos.trans hvpos,rfl,by unfold base at *; omega,
    hhi,hlast,hmem,Raw.tail_zero h run htzero,?_⟩
  cases result with
  | none => exact hflag
  | some B =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [hflag]; exact one_ne_zero
    · rw [h₁]; exact hmout.parts.1.parts.2.listAt
    · rw [output_length]
      exact Expr.eval_load_of_eq (Expr.eval_const (Nat.two_pow_pos _)) (hmem 0 (by simp))
    · rw [output_length,integer_length]; omega
    · rw [h₁,output_length]; omega
    · rw [h₁]; omega

end GraphicMI.Ram.PackTrial
