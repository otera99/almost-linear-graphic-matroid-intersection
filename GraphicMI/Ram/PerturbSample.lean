module

public import GraphicMI.Ram.SignedPerturb
public import GraphicMI.Ram.SampleTable

/-!
# The exact perturbation distribution from a RAM loop

The dyadic range ensures that every tape terminates and consumes exactly
one random word per perturbation. An arbitrary enumeration of local labels
identifies the array with the first field of the algorithm's trial tape.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb.Sampled

open WordRAM RangeSampler MeasureTheory Restart

variable {w R N b m : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
  (order : Fin m ≃ E) (h : Nat.clog 2 R ≤ w) (ω : Bits)

theorem dyadic (N b : ℕ) : 2 ^ Nat.clog 2 (perturbRange N b) = perturbRange N b := by
  simp only [perturbRange,Nat.clog_pow 2 _ (by decide)]

theorem many_read (he : 2 ^ Nat.clog 2 R = R) (m : ℕ) :
    ∃ x, ((exactRange w R h).many m).read ω = some (m*w,x) := by
  let P := exactRange w R h
  induction m generalizing ω with
  | zero => rw [Nat.zero_mul]; exact ⟨Fin.elim0,rfl⟩
  | succ m ih =>
    have hv : candidate w (Nat.clog 2 R) ω 0 < R :=
      (readWord_lt _ _ _).trans_eq he
    let x : Fin R := ⟨_,hv⟩
    have hx : P.read ω = some (w,x) :=
      read_iff.mpr ⟨0,⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,rfl⟩,one_mul _⟩
    obtain ⟨y,hy⟩ := ih (skipBits w ω)
    have hz : (P.pair (P.many m)).read ω = some ((m+1)*w,(x,y)) :=
      (P.sequence_iff _).mpr ⟨w,m*w,hx,hy,by rw [Nat.succ_mul,Nat.add_comm]⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,hz,rfl⟩⟩

variable [NeZero R]

noncomputable def sample := (indexed order h).value ω

theorem indexed_read (he : 2 ^ Nat.clog 2 R = R) :
    (indexed order h).read ω = some (m*w,sample order h ω) ∧
    ((exactRange w R h).many m).read ω = some (m*w,sample order h ω ∘ order) := by
  obtain ⟨x,hx⟩ := many_read h ω he m
  let y := Equiv.arrowCongr order (Equiv.refl (Fin R)) x
  have hy : (indexed order h).read ω = some (m*w,y) :=
    Option.map_eq_some_iff.mpr ⟨_,hx,rfl⟩
  have hv : sample order h ω = y := congrArg Prod.snd ((indexed order h).packet_read hy)
  have hxy : y ∘ order = x := by ext; simp [y]
  rw [hv,hxy]
  exact ⟨hy,hx⟩

theorem independent (he : 2 ^ Nat.clog 2 R = R) (A : Set (E → Fin R))
    {S : Set Bits} (hs : MeasurableSet S) :
    coins {ω | sample order h ω ∈ A ∧ skipBits (m*w) ω ∈ S} =
      uniform (E → Fin R) A * coins S := by
  have hrest : (indexed order h).rest = skipBits (m*w) := by
    funext σ
    rw [PrefixSampler.rest,(indexed order h).packet_read (indexed_read order h σ he).1]
  exact hrest ▸ (indexed order h).joint A hs

theorem fill (he : 2 ^ Nat.clog 2 R = R) {a : ℕ} {st : State}
    (regs : SampleRegs) (p : Program) (hw : 1 < 2^w)
    (hs : regs.Inputs st R a m) (ha : a+m < 2^w) :
    ∃ z, Runs w p ω regs.fill st .normal z (34*m+4) ∧
      regs.Post st z a (m*w) (sample order h (skipBits st.pos ω) ∘ order) ∧
      ListAt z.mem a (draws (sample order h (skipBits st.pos ω) ∘ order)) := by
  have hq := (indexed_read order h (skipBits st.pos ω) he).2
  obtain ⟨d,z,hc,_,hr,hpost⟩ := regs.fill_read h p hw hs ha hq
  have hw' : 0 < w := Nat.pos_of_ne_zero (by intro heq; simp [heq] at hw)
  have hd := Nat.eq_of_mul_eq_mul_right hw' hc
  subst d
  refine ⟨z,by rwa [show 34*m+4 = 12*m+22*m+4 by omega],hpost,?_⟩
  intro i hi
  rw [draws_length] at hi
  simpa [draws] using hpost.2.2.2.1 ⟨i,hi⟩

end GraphicMI.Ram.Perturb.Sampled
