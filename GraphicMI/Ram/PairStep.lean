module

public import GraphicMI.Ram.PairFrame
public import GraphicMI.Ram.PairTime
public import GraphicMI.Ram.PairSlots

/-! One execution of the scaled pair algorithm at an arbitrary restart
position. Its logical random experiment, including the adaptive sizes of
the two recursive calls, is independent of the workspace addresses. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM WordRAM.Sep TrialSetup ScaledTrial Fresh Fresh.Driver Normalize FlowDriver
open PackingRoot (Pair lift)
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000
set_option maxRecDepth 3600

variable {m n r N b d A W k l t D c ℓ : ℕ} {Q : Program} {δ : ℝ}
    (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (X : Raw.Src G (live G H) N) (Y : Raw.Src H (live G H) N)
    (hn : Fintype.card (Fin (live G H).card ⊕ Fin (live G H).card) ≤ N)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)

def output (Z : Pair G H k l) := ColorPublisher.pairField (some (lift G H Z))

@[simp] theorem output_length (Z : Pair G H k l) : (output G H Z).length = m+m :=
  ColorPublisher.pairField_length _

noncomputable def experiment (Q : Program) (c D b A : ℕ) :=
  Fresh.pair X Y hn (prog Q c) (scale D+4)
    (fixed (Child.graph G (live G H)) N b A) (fixed (Child.graph H (live G H)) N b A)
    () () hk hl uk ul (a ∘ Restrict.index (live G H))

theorem step (h : PackingBudget.Ready Q c D N b d ℓ W δ) (hQ : Q.IsDeterministic)
    (hm : m ≤ N) (hkl : k+l ≤ N) (hk' : k+l ≤ 2*(m+1))
    (hA : A ≤ N^d) (hone : 1 ≤ A) (ha : ∀ i, (a i).natAbs ≤ A)
    (hxs : 6+6*m < 2^W)
    (ht : (Node.charge N b W (ℓ+2) δ+300)*((8*(Ram.bits N+1)*(m+1):ℕ):ℝ≥0∞) +
      ((1000000*(m+1)*Ram.bits N^3+1000*W+1000*b:ℕ):ℝ≥0∞) ≤ (t:ℝ≥0∞)) :
    let s : Settings N b d W := ⟨h.localRun.allow.1,h.localRun.setup⟩
    let T := experiment G H a X Y hn hk hl uk ul Q c D b A
    let R := ForestRound.exponent D+2
    Repeat.Step (inputWords G H a N b A k l) (output G H) len W N R 1 t
      (program Q c R) call (attempt (s.sampler A) T) (sampling (s.sampler A) (s.bill A) T) := by
  intro s T R j st hj hst q ω Z hread
  let base := st.regs 1
  let x := layout m k l base
  let p := program Q c R
  obtain ⟨_,hbody,hinit,hguard,hentry,hdriver⟩ := links Q c R
  obtain ⟨hJ,hstart,hfit,hlimit⟩ := room h hj hst.space hm hkl
  have henv : env m k l base+4 < 2^W := by unfold start at hfit; unfold base; omega
  have hdst : dst m base + 2*(k+l) < 2^W := by unfold env at henv; omega
  let C := Node.machine m (env m k l base+5) (env m k l base+5+m) hdriver h.localRun hQ hA hone henv hJ
  have hslot : PackTrial.inner N j+1+PackingRoot.slots C k l ≤ C.J :=
    slots C rfl hkl (h.stride A hA)
  have hσ := (Node.parts (Node.driver_parts hdriver).2).2.2
  let y := startState [m,N,b,A,k,l,base] st.mem st.pos
  have he : evalArgs W st args = some [m,N,b,A,k,l,base] := (eval hxs hst.cells).1
  have hy : WordsOk W y := wordsOk_startState (evalArgs_lt hst.words.1 hst.words.2 he) hst.words.2
  have hregs : y.regs = argRegs [m,N,b,A,k,l,base] := rfl
  let y₁ := {y with regs := Function.update y.regs 7 (start m k l base)}
  let y₂ := {y₁ with regs := Function.update y₁.regs 8 0}
  have he₁ := (eval_inner (base := base) (u := y₁) (v := y₂) (last := 0) hxs hfit hregs rfl rfl).1
  have ho := Raw.own_input hst
  change Owned W Heap.empty (Assn.list 0 (inputWords G H a N b A k l) * tail W base) y at ho
  rw [alloc hfit] at ho
  obtain ⟨u,t₁,_,h₁,ht₁,hpos₁,hreg₁,rfl,hmem₁⟩ :=
    Call.frame (UnitEnv.run (by omega : 5 < 2^W) hinit hfit (skipBits y.pos ω))
      (Flat.free _ _) _ 7 hy he₁ ho rfl
  change Owned W Heap.empty (C.P * reserved G H a N b A k l base C.w) u at hmem₁
  rw [handoff] at hmem₁
  have hu : WordsOk W u := (h₁.wordsOk hy).1
  have he₂ := (eval_inner (base := base) (v := {u with regs := Function.update u.regs 8 0})
    (last := 0) hxs hfit hregs hreg₁ rfl).2.1
  have hsu : skipBits u.pos ω = skipBits st.pos ω := by rw [hpos₁]; rfl
  obtain ⟨v,t₂,last,h₂,ht₂,hpos₂,hreg₂,hlast,hmem₂⟩ :=
    Call.frame (PackingRoot.run C G H a x X Y hn hk hl uk ul h.localRun hentry hσ hQ
      rfl rfl rfl le_rfl hm hA ha hJ hslot hstart hdst Z hread)
      (before_flat C) _ 8 hu he₂ hmem₁ hsu
  dsimp only [x] at hmem₂
  rw [guard_input (Z.map (lift G H)) C] at hmem₂
  have hv : WordsOk W v := (h₂.wordsOk hu).1
  have he₃ := (eval_inner (base := base) hxs hfit hregs hreg₁ hreg₂).2.2
  obtain ⟨z,t₃,_,h₃,ht₃,hpos₃,hreg₃,rfl,hmem₃⟩ :=
    Call.frame (publish (Z.map (lift G H)) hguard hfit (σ := skipBits v.pos ω))
      (guard_flat _) _ 9 hv he₃ hmem₂ rfl
  have hx : base < 2^W := hst.words.1 1
  have hlow := next_free _ hmem₃ hx
  have hlast' : last ≤ frontier N R (j+1) := by
    rw [PackTrial.zoom]
    exact hlast.trans (Nat.mul_le_mul_right _ hslot)
  let out := {z with regs := Function.update st.regs 3 last}
  have hret : Runs W p ω (.ret (.reg 8)) z (.returned last) z 2 := by
    exact runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hreg₃,hreg₂],rfl,rfl,rfl⟩
  have hb : Runs W p ω body y (.returned last) z (t₁+(t₂+(t₃+2+1)+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,
      runs_seq_iff.mpr (.inr ⟨_,_,_,h₃,hret,rfl⟩),rfl⟩),rfl⟩)
  have run : Runs W p ω call st .normal out (argsSize args+(t₁+(t₂+(t₃+2+1)+1)+1)+1) :=
    runs_call_iff.mpr ⟨_,_,_,_,_,he,hbody,hb,rfl,rfl,rfl⟩
  have hview := Raw.view hmem₃
  have hcells : ListAt out.mem 0 (inputWords G H a N b A k l) := hview.parts.2.parts.1.parts.1.listAt
  have htail : Raw.View (Assn.free last (2^W-last)) out := hview.parts.2.parts.2
  have hbase : out.regs 1 = base := by simp [out,base]
  have hflag : out.mem (out.regs 1) = Child.status (Z.map (lift G H)) := by
    rw [hbase]
    exact hview.parts.1.parts.1.parts.2.get
  refine ⟨out,_,last,run,?_,?_,rfl,hlow.le,hlast'.trans_lt hlimit,hlast',hcells,
    Raw.tail_zero hst run htail,?_⟩
  · exact total h.localRun hm (live_le G H) hk' ht₁ ht₂ ht₃ ht
  · change z.pos = y.pos+q
    rw [hpos₃,hpos₂,hpos₁,Nat.add_zero,Nat.add_zero]
  cases Z with
  | none => exact hflag
  | some B =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [hflag]; exact one_ne_zero
    · rw [hbase]; exact hview.parts.1.parts.2.listAt
    · rw [output_length]; exact (eval hxs hcells).2
    · rw [output_length,input_length]; omega
    · rw [hbase,output_length]
      unfold start env dst ans at hfit
      unfold base
      omega
    · rw [hbase]
      unfold start env dst ans at hfit
      unfold base
      omega

end GraphicMI.Ram.PairEntry
