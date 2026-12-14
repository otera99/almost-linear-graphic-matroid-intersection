module

public import GraphicMI.Ram.PackEval
public import GraphicMI.Ram.PackMemory

/-! Save the root count before entering the weighted split. After its
return only the address of the children and the saved count are needed. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup
open scoped ENNReal

set_option maxHeartbeats 1900000
variable {w m n N b A k f : ℕ} {p : Program} {st : State} {hf : Heap}
    (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (x : Addr)

def hold (z : State) (c : ℕ) := {z with regs := Function.update z.regs 12 c}

theorem enter (ω : Bits) (hp : p.HasAt f (launchCode f))
    (hw : 18 < 2^w) (hx : x.out m k < 2^w) (hs : WordsOk w st)
    (hr : st.regs = argRegs (x.args m N b A k))
    (ho : Owned w hf (before G a x w) st) :
    ∃ z t, Runs w p ω (.call 10 f Arg.enter) st .normal z t ∧
      Runs w p ω (.assign 12 Arg.count) z .normal (hold z (Size G)) (Arg.count.size+1) ∧
      z.pos = st.pos ∧ t ≤ launchTime m (Size G) + 11 ∧
      Regs x m k (hold z (Size G)) ∧
      evalArgs w (hold z (Size G)) Arg.node =
        some (ScaledTrial.Node.params (x.place m k) k (Child.vertices G (Normalize.live G G))) ∧
      Owned w hf (initialized G a x N b A k w) (hold z (Size G)) := by
  have hv : evalArgs w st Arg.enter = some (x.args m N b A k) := by
    cases st
    simp only at hr
    subst_vars
    rfl
  obtain ⟨z,t,y,hz,hpos,hregs,ht,hpost⟩ := Owned.call_at (x := ()) 10 ω hp (no_rand _)
    (launch_meets (N := N) (b := b) (A := A) (k := k) G a x
      (by omega : 7 < 2^w) (Padded.placed _ _)) hs hv
    (ho.mono (by intro g c hg; exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hx⟩,hg⟩))
    (fun _ => Flat.mul (Flat.pure _) (flat_init G a x))
  obtain ⟨g,hg,rest⟩ := hpost
  obtain ⟨rfl,hini⟩ := Assn.pure_mul_apply.mp hg
  have hi : Owned w hf (initialized G a x N b A k w) z := ⟨g,hini,rest⟩
  have hrz : Regs x m k z := by constructor <;> rw [hregs,hr] <;> rfl
  have hr' : Regs x m k (hold z (Size G)) := by
    constructor <;> simp only [hold,hregs,hr] <;> rfl
  refine ⟨z,t,hz,runs_assign_iff.mpr ⟨Size G,load_count hrz hw hx (Raw.view hi),rfl,rfl,rfl⟩,
    hpos,?_,hr',node_eval hr' hw hx ?_,hi⟩
  · rw [Arg.enter_size] at ht
    unfold Size
    omega
  · simp [hold,hregs]

theorem verify_args {z y : State} {c last : ℕ} (hr : Regs x m k (hold z c))
    (hy : y.regs = Function.update (hold z c).regs 11 last)
    (hw : 18 < 2^w) (hx : x.out m k < 2^w) :
    evalArgs w y Arg.verify = some [x.env k,0,c,k/2,k-k/2,x.out m k,last,x.base,x.base+1] := by
  have hr' : Regs x m k y := by
    constructor <;> simp [hy,hr.edges,hr.base,hr.budget]
  exact verify_eval hr' hw hx (by simp [hy,hold]) (by simp [hy])

theorem glue {u v a b c i q q₀ q₁ last : ℕ} {ω : Bits} {z y r : State}
    (h₁ : Runs w p ω (.call 10 (f+1) Arg.enter) st .normal z a)
    (h₀ : Runs w p ω (.assign 12 Arg.count) z .normal (hold z i) (Arg.count.size+1))
    (h₂ : Runs w p ω (.call 11 u Arg.node) (hold z i) .normal y b)
    (h₃ : Runs w p ω (.call 12 v Arg.verify) y .normal r c)
    (hr : r.regs = Function.update y.regs 12 last)
    (hz : z.pos = st.pos) (hy : y.pos = (hold z i).pos+q₀) (hpos : r.pos = y.pos+q₁)
    (ht : q = q₀+q₁) :
    Runs w p ω (body (f+1) u v) st (.returned last) r
      (a+(Arg.count.size+1+(b+(c+2+1)+1)+1)+1) ∧ r.pos = st.pos+q := by
  have hret : Runs w p ω (.ret (.reg 12)) r (.returned last) r 2 := by
    refine runs_ret_iff.mpr ⟨last,?_,rfl,rfl,rfl⟩
    simp [Expr.eval,hr]
  dsimp only [hold] at hy
  exact ⟨runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₀,
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₃,hret,rfl⟩),rfl⟩),rfl⟩),rfl⟩),by omega⟩

end GraphicMI.Ram.PackTrial
