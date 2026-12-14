module

public import GraphicMI.SequentialTape
import WordRAM.Exec

/-!
# Filling a consecutive array of uniform bounded integers

A statement with five register parameters. The end address is exclusive.
Only the write pointer, scratch register and requested array change.
The bound and modulus can be reused for later reads.
-/

@[expose] public section

namespace GraphicMI

open WordRAM RangeSampler MeasureTheory
open scoped ENNReal

namespace PrefixSampler

variable {α : Type*} [Fintype α] (P : PrefixSampler α)
  {t q : ℕ} {ω : Bits} {x : Fin (t+1) → α}

theorem many_split (h : (P.many (t+1)).read ω = some (q,x)) :
    ∃ a b, P.read ω = some (a,x 0) ∧
      (P.many t).read (skipBits a ω) = some (b,Fin.tail x) ∧ a+b = q := by
  simp only [many, map, Option.map_eq_some_iff] at h
  obtain ⟨⟨k,z⟩,hz,he⟩ := h
  have hq : k = q := (Prod.mk.inj he).1
  have hx : z = (x 0,Fin.tail x) := (Fin.consEquiv (fun _ : Fin (t+1) => α)).eq_symm_apply.mpr
    (Prod.mk.inj he).2
  subst k z
  exact (P.sequence_iff (P.many t)).mp hz

end PrefixSampler

namespace Ram

structure SampleRegs where
  bound : ℕ
  modulus : ℕ
  dst : ℕ
  ptr : ℕ
  stop : ℕ
  separate : ptr ≠ dst
  stable : ∀ i, i = bound ∨ i = modulus ∨ i = stop → i ≠ dst ∧ i ≠ ptr

namespace SampleRegs

def body (R : SampleRegs) : Stmt :=
  .seq (sampleRange R.bound R.modulus R.dst)
    (.seq (.store (.reg R.ptr) (.reg R.dst))
      (.assign R.ptr (.bin .add (.reg R.ptr) (.const 1))))

def fill (R : SampleRegs) : Stmt :=
  .loop (.bin .lt (.reg R.ptr) (.reg R.stop)) R.body

def Inputs (R : SampleRegs) (st : State) (n a t : ℕ) : Prop :=
  st.regs R.bound = n ∧ st.regs R.modulus = 2 ^ Nat.clog 2 n ∧
  st.regs R.ptr = a ∧ st.regs R.stop = a+t

def Post (R : SampleRegs) {n t : ℕ} (st z : State) (a q : ℕ) (x : Fin t → Fin n) : Prop :=
  z.pos = st.pos+q ∧ z.regs R.ptr = a+t ∧
  (∀ i, i ≠ R.dst → i ≠ R.ptr → z.regs i = st.regs i) ∧
  (∀ i : Fin t, z.mem (a+i.val) = (x i).val) ∧
  ∀ j, j < a ∨ a+t ≤ j → z.mem j = st.mem j

variable {w n t a q : ℕ} {st : State} {ω : Bits} (R : SampleRegs)
  (h : Nat.clog 2 n ≤ w)

private theorem step (p : Program) (hw : 1 < 2^w)
    (hs : R.Inputs st n a (t+1)) (ha : a+(t+1) < 2^w)
    {x : Fin n} (hq : (exactRange w n h).read (skipBits st.pos ω) = some (q,x)) :
    ∃ j u, q = (j+1)*w ∧
      draws w (Nat.clog 2 n) n (skipBits st.pos ω) = ((j+1 : ℕ) : ℝ≥0∞) ∧
      Runs w p ω R.body st .normal u (12*(j+1)+18) ∧
      R.Inputs u n (a+1) t ∧ u.pos = st.pos+q ∧
      (∀ i, i ≠ R.dst → i ≠ R.ptr → u.regs i = st.regs i) ∧
      u.mem = Function.update st.mem a x.val := by
  obtain ⟨hb,hm,hptr,hend⟩ := hs
  obtain ⟨j,hj,hr,hd⟩ := sampleRange_read p hw h (R.stable _ (.inr (.inl rfl))).1
    (R.stable _ (.inl rfl)).1 hb hm hq
  let v := deliver st R.dst x.val q
  let y := {v with mem := Function.update st.mem a x.val}
  let u := {y with regs := Function.update v.regs R.ptr (a+1)}
  have hy : Runs w p ω (.store (.reg R.ptr) (.reg R.dst)) v .normal y 3 :=
    runs_store_iff.mpr ⟨a,x.val,by simp [Expr.eval,v,deliver,R.separate,hptr],
      by simp [Expr.eval,v,deliver],rfl,rfl,rfl⟩
  have hu : Runs w p ω (.assign R.ptr (.bin .add (.reg R.ptr) (.const 1))) y .normal u 4 :=
    runs_assign_iff.mpr ⟨a+1,by
      simp [Expr.eval,BinOp.eval,y,v,deliver,R.separate,hptr,hw,show a+1 < 2^w by omega],
      rfl,rfl,rfl⟩
  have stable (i) (hi : i ≠ R.dst) (hi' : i ≠ R.ptr) : u.regs i = st.regs i := by
    simp [u,v,deliver,hi,hi']
  refine ⟨j,u,hj,hd,runs_seq_iff.mpr (.inr ⟨v,_,8,hr,
    runs_seq_iff.mpr (.inr ⟨y,3,4,hy,hu,rfl⟩),by omega⟩),?_,rfl,stable,rfl⟩
  have keep (i) (hi : i = R.bound ∨ i = R.modulus ∨ i = R.stop) :=
    stable i (R.stable i hi).1 (R.stable i hi).2
  exact ⟨(keep _ (.inl rfl)).trans hb, (keep _ (.inr (.inl rfl))).trans hm,
    by simp [u], (keep _ (.inr (.inr rfl))).trans (by omega)⟩

variable [NeZero n]

noncomputable def words (h : Nat.clog 2 n ≤ w) (t : ℕ) (ω : Bits) : ℝ≥0∞ :=
  let P := exactRange w n h
  ∑ i ∈ Finset.range t, draws w (Nat.clog 2 n) n ((P.rest^[i]) ω)

theorem words_succ (t : ℕ) (ω : Bits) :
    words h (t+1) ω = draws w (Nat.clog 2 n) n ω + words h t ((exactRange w n h).rest ω) := by
  simp only [words, Finset.sum_range_succ', Function.iterate_zero_apply, Function.iterate_succ_apply]
  rw [add_comm]

/-- Every terminating read of the batch sampler has this concrete execution.
The charge d counts every random word, including all rejections. -/
theorem fill_read (p : Program) (hw : 1 < 2^w) (hs : R.Inputs st n a t) (ha : a+t < 2^w)
    {x : Fin t → Fin n}
    (hq : ((exactRange w n h).many t).read (skipBits st.pos ω) = some (q,x)) :
    ∃ d z, q = d*w ∧ words h t (skipBits st.pos ω) = (d : ℝ≥0∞) ∧
      Runs w p ω R.fill st .normal z (12*d+22*t+4) ∧ R.Post st z a q x := by
  induction t generalizing a q st with
  | zero =>
    have hq0 : q = 0 := congrArg Prod.fst (Option.some.inj hq.symm)
    subst q
    refine ⟨0,st,by simp,by simp [words],runs_loop_iff.mpr (.inl ⟨?_,rfl,rfl,rfl⟩),
      by simp,hs.2.2.1,fun _ _ _ => rfl,fun i => Fin.elim0 i,fun _ _ => rfl⟩
    simp [Expr.eval,BinOp.eval,hs.2.2.1,hs.2.2.2]
  | succ t ih =>
    let P := exactRange w n h
    obtain ⟨q₁,q₂,h₁,h₂,rfl⟩ := P.many_split hq
    obtain ⟨j,u,hj,hd,hu,hinput,hpos,hreg,hmem⟩ := R.step h p hw hs ha h₁
    have hskip : skipBits u.pos ω = skipBits q₁ (skipBits st.pos ω) := by
      funext k
      simp [skipBits,hpos,Nat.add_assoc]
    have he : P.rest (skipBits st.pos ω) = skipBits u.pos ω := by
      rw [PrefixSampler.rest,P.packet_read h₁,hskip]
    obtain ⟨d,z,hq₂,hwords,hz,hout⟩ := ih hinput (by omega) (x := Fin.tail x) (q := q₂)
      (by rwa [hskip])
    refine ⟨j+1+d,z,by rw [Nat.add_mul,hq₂,hj],?_,?_,?_⟩
    · rw [words_succ,hd,he,hwords]
      simp only [Nat.cast_add]
    · refine runs_loop_iff.mpr (.inr (.inr ⟨1,u,_,_,?_,by decide,hu,hz,by
        change _ = 3 + _ + _ + 1
        omega⟩))
      simp [Expr.eval,BinOp.eval,hs.2.2.1,hs.2.2.2,hw]
    · obtain ⟨hp,hptr,hreg',hdata,hframe⟩ := hout
      refine ⟨by omega,by omega,fun i hi hi' => (hreg' i hi hi').trans (hreg i hi hi'),?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · change z.mem (a+0) = _
          rw [Nat.add_zero,hframe a (.inl (Nat.lt_succ_self _)),hmem,Function.update_self]
        · have hx := hdata k
          rw [show a+1+k.val = a+(k.val+1) by omega] at hx
          exact hx
      · intro i hi
        rw [hframe i (by omega),hmem,Function.update_of_ne (by omega : i ≠ a)]

end SampleRegs
end Ram
end GraphicMI
