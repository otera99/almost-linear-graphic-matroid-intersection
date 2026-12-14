module

public import GraphicMI.Ram.TrialDraw

/-!
# Fill both arrays with one call

The perturbation modulus is already a power of two. The first loop
increments the write pointer up to the start of the second array and
the second loop advances it to the end. Each uses its predecessor's
actual coin position.
-/

@[expose] public section

namespace GraphicMI.Ram.TrialDraw
open WordRAM WordRAM.Sep RangeSampler MeasureTheory
open scoped ENNReal

def firstRegs : SampleRegs := ⟨0,0,6,3,4,by decide,by intro i hi; omega⟩
def secondRegs : SampleRegs := ⟨1,2,6,3,5,by decide,by intro i hi; omega⟩

def draw : Stmt := .seq firstRegs.fill secondRegs.fill

def Args (w : ℕ) (st : State) (args : List Expr) (R n a m t : ℕ) :=
  evalArgs w st args = some [R,n,modulus n,a,a+m,a+m+t]

def charge (args : List Expr) (m t d : ℕ) := argsSize args + 12*d + 22*(m+t) + 10

variable {R n w m t f r a q q' : ℕ} {p : Program} {st : State} {args : List Expr}
  {ω : Bits} {x : Fin m → Fin R} {y : Fin t → Fin n} [NeZero R] [NeZero n]
  (hr : Nat.clog 2 R ≤ w) (hn : Nat.clog 2 n ≤ w)

theorem draw_read (r : ℕ) (hp : p.procs[f]? = some draw)
    (hw : 1 < 2^w) (hi : Args w st args R n a m t) (ha : a+m+t < 2^w)
    (hd : modulus R = R)
    (hx : ((exactRange w R hr).many m).read (skipBits st.pos ω) = some (q,x))
    (hy : ((exactRange w n hn).many t).read (skipBits q (skipBits st.pos ω)) = some (q',y)) :
    ∃ d z, q+q'=d*w ∧
      SampleRegs.words hr m (skipBits st.pos ω) +
        SampleRegs.words hn t (skipBits q (skipBits st.pos ω)) = (d:ℝ≥0∞) ∧
      Runs w p ω (.call r f args) st .normal z (charge args m t d) ∧
      Wrote st z r a (q+q') (m+t) (values x ++ values y) := by
  let u := startState [R,n,modulus n,a,a+m,a+m+t] st.mem st.pos
  have hu : firstRegs.Inputs u R a m := ⟨rfl,hd.symm,rfl,rfl⟩
  obtain ⟨d₁,v,h₁,hc₁,hr₁,hv₀,hv₁,hv₂,hv₃,hv₄⟩ :=
    firstRegs.fill_read hr p hw hu (by omega) hx
  have hv : secondRegs.Inputs v n (a+m) t := by
    exact ⟨hv₂ 1 (by decide) (by decide), hv₂ 2 (by decide) (by decide),
      hv₁,hv₂ 5 (by decide) (by decide)⟩
  have hskip : skipBits v.pos ω = skipBits q (skipBits st.pos ω) := by
    rw [hv₀]
    funext i
    exact congrArg ω (Nat.add_assoc _ _ _)
  obtain ⟨d₂,z,h₂,hc₂,hr₂,hz₀,_,_,hz₃,hz₄⟩ :=
    secondRegs.fill_read hn p hw hv ha (q := q') (x := y) (by rwa [hskip])
  let z' := {z with regs := Function.update st.regs r 0}
  rw [show u.pos = st.pos by rfl] at hc₁
  refine ⟨d₁+d₂,z',by rw [h₁,h₂,Nat.add_mul],by rw [←hskip,hc₁,hc₂,Nat.cast_add],?_,?_,rfl,?_,?_⟩
  · refine runs_call_iff.mpr ⟨_,_,.normal,_,_,hi,hp,runs_seq_iff.mpr
      (.inr ⟨_,_,_,hr₁,hr₂,rfl⟩),rfl,rfl,?_⟩
    unfold charge
    omega
  · change z.pos = _
    rw [hz₀,hv₀,Nat.add_assoc]
    rfl
  · apply listAt_append.mpr
    rw [values_length]
    constructor
    · intro i hi
      rw [values_length] at hi
      change z.mem _ = _
      rw [hz₄ _ (.inl (by omega))]
      simpa [values] using hv₃ ⟨i,hi⟩
    · intro i hi
      rw [values_length] at hi
      simpa [values,z'] using hz₃ ⟨i,hi⟩
  · intro i hi
    exact (hz₄ i (by omega)).trans (hv₄ i (by omega))

theorem draw_steps (args : List Expr) (pos : ℕ) {d : ℕ}
    (h : SampleRegs.words hr m (skipBits pos ω) +
      SampleRegs.words hn t (skipBits q (skipBits pos ω)) = (d:ℝ≥0∞)) :
    (charge args m t d : ℝ≥0∞) = (argsSize args : ℝ≥0∞) +
      (SampleRegs.steps hr m pos ω + SampleRegs.steps hn t 0 (skipBits q (skipBits pos ω))) + 2 := by
  have he (σ : Bits) : skipBits 0 σ = σ := by funext i; simp [skipBits]
  simp only [charge,SampleRegs.steps,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,he,←h]
  ring

end GraphicMI.Ram.TrialDraw
