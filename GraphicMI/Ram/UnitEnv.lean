module

public import GraphicMI.Ram.NodeMachine
public import WordRAM.Std.Array

/-! An immutable table of unit profits for the entire recursion.
Its creation costs linear time only once per trial. -/

@[expose] public section
namespace GraphicMI.Ram.UnitEnv
open WordRAM WordRAM.Sep WordRAM.Std ScaledTrial.Node TrialSetup Fresh.Driver
open scoped ENNReal

wram_def write (fillP : ℕ) (m,N,b,A,x) {
  mem[x] := N
  mem[x+1] := b
  mem[x+2] := A
  mem[x+3] := x+5
  mem[x+4] := x+5+m
  t := fillP(x+5+m,m,1)
  return x+5+m+m
}

def code (f : ℕ) := [write (f+1),fill]

theorem no_rand (f : ℕ) : ∀ s ∈ code f, s.NoRand := by
  intro s hs
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> wram_no_rand

def time (m : ℕ) := 14*m+110

def spec (m N b A x w : ℕ) : Spec Unit where
  pre _ args := ⌜args = [m,N,b,A,x] ∧ x+5+m+m < 2^w⌝ * Assn.free x (5+m+m)
  post _ _ r := ⌜r = x+5+m+m⌝ * workspace m x (x+5) (x+5+m) N b A

variable {p : Program} {m N b A x w f : ℕ}

theorem columns :
    workspace m x (x+5) (x+5+m) N b A =
      Assn.list x [N,b,A,x+5,x+5+m] * (Assn.free (x+5) m *
        Assn.list (x+5+m) (List.replicate m 1)) := by
  simp [workspace,environment,Perturb.signs,Perturb.mags,ones,Perturb.sign,List.ofFn_const,Assn.free]

set_option maxHeartbeats 1500000 in
theorem meets (hw : 5 < 2^w) (hp : p.HasAt f (code f)) :
    Meets w p f ((spec m N b A x w).withCost fun _ _ => time m) := by
  have h₀ : p.procs[f]? = some (write (f+1)) := hp.head
  have h₁ := fill_meets (p := p) (f := f+1) (w := w) (hp 1 (by simp [code]))
  have hs : Assn.free x (5+m+m) = Assn.list x [0,0,0,0,0] * Assn.free (x+5) m *
      Assn.list (x+5+m) (List.replicate m 0) := by
    rw [Assn.free_add' x (5+m),Assn.free_add' x 5,Nat.add_assoc x 5 m]
    rfl
  sep_enter obj
  sep_apply hs
  iterate 5 sep_step
  sep_step from (List.replicate m 0,1)
  dsimp only [Spec.withCost,spec,List.length_replicate]
  rw [columns]
  unfold time
  sep_run

theorem run (hw : 5 < 2^w) (hp : p.HasAt f (code f)) (hx : x+5+m+m < 2^w) (σ : Bits) :
    Call w p f [m,N,b,A,x] σ 0 ((time m:ℝ≥0∞)+1) (Assn.free x (5+m+m)) (·=x+5+m+m)
      (fun _ => workspace m x (x+5) (x+5+m) N b A) := by
  intro st args hf ω r hword hv ho _
  obtain ⟨z,t,y,hr,hpos,hreg,ht,hpost⟩ := Owned.call_at (x := ()) r ω hp (no_rand _)
    (meets (m := m) (N := N) (b := b) (A := A) (x := x) hw (Padded.placed _ _)) hword hv
    (ho.mono (by intro g c hg; exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hx⟩,hg⟩))
    (fun _ => Flat.mul (Flat.pure _) flat_workspace)
  obtain ⟨g,hg,rest⟩ := hpost
  obtain ⟨hy,hh⟩ := Assn.pure_mul_apply.mp hg
  refine ⟨z,t,y,hr,?_,hpos,hreg,hy,g,hh,rest⟩
  simpa only [Nat.cast_add,Nat.cast_one,add_comm,add_assoc,add_left_comm] using
    (Nat.cast_le (α := ℝ≥0∞)).mpr ht

end GraphicMI.Ram.UnitEnv
