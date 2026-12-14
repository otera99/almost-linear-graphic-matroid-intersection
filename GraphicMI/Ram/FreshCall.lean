module

public import GraphicMI.Ram.FreshEnds

/-! Framed calls at the current bit position, with additive running times. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep TrialSetup
open scoped ENNReal

variable {w f t q r : ℕ} {p : Program} {P Q R : Assn} {T : ℝ≥0∞}
    {vs : List ℕ} {body : Stmt} {σ : Bits} {post : ℕ → Assn} {ret : ℕ → Prop}

def Call (w : ℕ) (p : Program) (f : ℕ) (vs : List ℕ) (σ : Bits) (q : ℕ)
    (T : ℝ≥0∞) (P : Assn) (ret : ℕ → Prop) (post : ℕ → Assn) : Prop :=
  ∀ {st : State} {args : List Expr} {hf : Heap} {ω : Bits} (r : ℕ),
    WordsOk w st → evalArgs w st args = some vs → Owned w hf P st → skipBits st.pos ω = σ →
    ∃ z t y, Runs w p ω (.call r f args) st .normal z t ∧
      (t : ℝ≥0∞) ≤ T + argsSize args ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs r y ∧ ret y ∧ Owned w hf (post y) z

def Body (w : ℕ) (p : Program) (body : Stmt) (vs : List ℕ) (σ : Bits) (q : ℕ)
    (T : ℝ≥0∞) (P : Assn) (ret : ℕ → Prop) (post : ℕ → Assn) : Prop :=
  ∀ {st : State} {hf : Heap} {ω : Bits},
    WordsOk w st → st.regs = argRegs vs → Owned w hf P st → skipBits st.pos ω = σ →
    ∃ z t y, Runs w p ω body st (.returned y) z t ∧
      (t : ℝ≥0∞) + 1 ≤ T ∧ z.pos = st.pos+q ∧ ret y ∧ Owned w hf (post y) z

theorem call (hp : p.procs[f]? = some body) (hb : Body w p body vs σ q T P ret post) :
    Call w p f vs σ q T P ret post := by
  intro st args hf ω r hw hv ho hs
  obtain ⟨z,t,y,hr,ht,hz,hy,ho'⟩ :=
    hb (wordsOk_startState (evalArgs_lt hw.1 hw.2 hv) hw.2) rfl ho hs
  refine ⟨{z with regs := Function.update st.regs r y},_,y,
    runs_call_iff.mpr ⟨_,_,_,_,_,hv,hp,hr,rfl,rfl,rfl⟩,?_,hz,rfl,hy,ho'⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc,add_comm T]
  exact add_le_add_right ht _

theorem Call.frame (h : Call w p f vs σ q T P ret post) (hf : Flat P) (R : Assn) :
    Call w p f vs σ q T (P*R) ret (fun y => post y*R) := by
  intro st args heap ω r hw hv ho hs
  obtain ⟨_,hP,hpost⟩ := ho.split hf
  obtain ⟨z,t,y,hr,hk,hz,hy,hret,hpost'⟩ := h r hw hv hP hs
  exact ⟨z,t,y,hr,hk,hz,hy,hret,hpost hpost'⟩

theorem Call.conseq {ret' : ℕ → Prop} {post' : ℕ → Assn} {U : ℝ≥0∞}
    (h : Call w p f vs σ q T P ret post) (hp : R ≤ P) (ht : T ≤ U)
    (hq : ∀ y, ret y → ret' y ∧ post y ≤ post' y) :
    Call w p f vs σ q U R ret' post' := by
  intro st args hf ω r hw hv ho hs
  obtain ⟨z,t,y,hr,hk,hz,hy,hret,hpost⟩ := h r hw hv (ho.mono hp) hs
  exact ⟨z,t,y,hr,hk.trans (add_le_add_left ht _),hz,hy,(hq y hret).1,hpost.mono (hq y hret).2⟩

theorem deterministic {y : ℕ} (hp : p.procs[f]? = some body)
    (h : Meets w p f ((finish vs y P Q).withCost fun _ _ => t)) (hd : body.NoRand)
    (hx : body.CallsIn ∅) (hq : Flat Q) :
    Call w p f vs σ 0 ((t:ℝ≥0∞)+1) P (·=y) (fun _ => Q) := by
  intro st args hf ω r hw hv ho hs
  have hk : Wide.KeepsPos w p f := by
    refine ⟨body,hp,?_⟩
    intro ω st o z t hr
    apply Wide.runs_keepsPos (S := ∅) (K := ∅) (fun _ he => he.elim)
      (fun _ he => he.elim) t ω _ _ _ _ hr hd
    simpa using hx
  obtain ⟨a,ha,hrest⟩ := ho
  obtain ⟨z,k,v,hr,hz,hy,ht,_,hpost,hrest'⟩ :=
    Owned.call r ω h hk hw hv (x := ()) (hf := hf)
      ⟨a,Assn.pure_mul_apply.mpr ⟨rfl,ha⟩,hrest⟩ (fun _ => Flat.mul (Flat.pure _) hq)
  obtain ⟨he,hq'⟩ := Assn.pure_mul_apply.mp hpost
  refine ⟨z,k,v,hr,(Nat.cast_le.mpr ht).trans ?_,hz,hy,he,_,hq',hrest'⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (argsSize args:ℝ≥0∞)]

end GraphicMI.Ram.Fresh.Driver
