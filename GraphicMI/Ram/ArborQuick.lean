module

public import GraphicMI.Ram.ArborQueryCode

/-! Direct publication of the empty partition or the compact spanning
forest. These two queries advance the arena by exactly m+1 words. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep WordRAM.Std TrialSetup Fresh.Driver Sampling
open ColorPublisher (colors field)
open scoped ENNReal

variable {m n k N b w u f T R pack base : ℕ} {x : PackTrial.Addr} {p : Program}
    (G : LGraph (Fin n) (Fin m))

noncomputable def column (k : ℕ) :=
  if k = 0 then List.replicate m 0 else flags (graph G)

theorem empty_eq : field (PackTrial.assign (some (empty G))) = column G 0 := by
  change colors (empty G).blocks = List.replicate m 0
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [colors,ColorPublisher.atRow,empty,ColorPublisher.seen]

theorem unit_eq : field (PackTrial.assign (some (unit G))) = column G 1 := by
  change colors (unit G).blocks = flags (graph G)
  unfold colors flags
  apply congrArg List.ofFn
  funext i
  change ColorPublisher.atRow (unit G).blocks 1 i = if i ∈ (unit G).labels then 1 else 0
  by_cases hi : i ∈ (unit G).labels
  · rw [ite_eq_left hi]
    exact ColorPublisher.hit (unit G).blocks (j := 0) (by decide) hi
  · rw [ite_eq_right hi]
    simpa only [colors,List.getElem_ofFn,Fin.eta] using
      (ColorPublisher.unused (unit G).blocks i).mpr hi

noncomputable def quickSpec (m₀ k u base w : ℕ) : Spec Unit where
  pre _ args := ⌜args = [m₀,k,u,base] ∧ m₀ = m ∧ base+(m+1) < 2^w ∧ 2 < 2^w⌝ *
    Assn.list u (flags (graph G)) * Assn.free base (m+1)
  post _ _ v := ⌜v = base+(m+1)⌝ * Assn.list u (flags (graph G)) *
    (base ↦ 1) * Assn.list (base+1) (column G k)

theorem quick_clean (f : ℕ) : ∀ s ∈ quickCode f, s.NoRand := by
  intro s hs
  simp only [quickCode,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> wram_no_rand

set_option maxHeartbeats 1200000 in
theorem quick_meets (hp : p.HasAt f (quickCode f)) :
    Meets w p f ((quickSpec G m k u base w).withCost fun _ _ => 30*m+100) := by
  have h0 : p.procs[f]? = some (quick (f+1)) := hp.head
  have hc := copy_meets (p := p) (w := w) (f := f+1) (hp 1 (by simp [quickCode]))
  have hlen : (flags (graph G)).length = m := flags_length _
  sep_enter obj
  sep_apply Assn.free_succ base m
  have he : Assn.free (base+1) m = Assn.list (base+1) (List.replicate m 0) := rfl
  sep_apply he
  sep_step
  sep_step
  · sep_step from (flags (graph G),List.replicate m 0)
    dsimp only [quickSpec,Spec.withCost,column]
    rw [ite_eq_right (by omega : k ≠ 0)]
    sep_run
  · dsimp only [quickSpec,Spec.withCost,column]
    rw [ite_eq_left (by omega : k = 0)]
    sep_run

noncomputable def prepared (k u base : ℕ) :=
  Assn.list u (flags (graph G)) * (base ↦ 1) * Assn.list (base+1) (column G k)

theorem quick_call {σ : Bits} (hp : p.HasAt f (quickCode f))
    (hb : base+(m+1) < 2^w) (hw : 2 < 2^w) :
    Call w p f [m,k,u,base] σ 0 (((30*m+100:ℕ):ℝ≥0∞)+1)
      (Assn.list u (flags (graph G)) * Assn.free base (m+1))
      (· = base+(m+1)) (fun _ => prepared G k u base) := by
  intro st args hf ω r hword hv ho _
  obtain ⟨z,t,y,hr,hpos,hreg,ht,hpost⟩ := Owned.call_at (x := ()) r ω hp (quick_clean _)
    (quick_meets (k := k) (u := u) (base := base) (w := w) G (Padded.placed _ _)) hword hv
    (ho.mono (by
      intro g c hg
      dsimp only [quickSpec]
      rw [mul_assoc]
      exact Assn.pure_mul_apply.mpr ⟨⟨rfl,rfl,hb,hw⟩,hg⟩))
    (fun _ => Flat.mul (Flat.mul (Flat.mul (Flat.pure _) (Flat.list _ _)) (Flat.cell _ _)) (Flat.list _ _))
  obtain ⟨g,hg,rest⟩ := hpost
  dsimp only [quickSpec] at hg
  rw [mul_assoc,mul_assoc] at hg
  obtain ⟨hy,hh⟩ := Assn.pure_mul_apply.mp hg
  refine ⟨z,t,y,hr,?_,hpos,hreg,hy,g,?_,rest⟩
  · simpa only [Nat.cast_add,Nat.cast_one,add_comm,add_assoc,add_left_comm] using
      (Nat.cast_le (α := ℝ≥0∞)).mpr ht
  · unfold prepared
    rwa [mul_assoc]

end GraphicMI.Ram.ArborTrial
