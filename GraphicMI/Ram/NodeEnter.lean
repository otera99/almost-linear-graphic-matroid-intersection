module

public import GraphicMI.Ram.NodeEval

/-! Materialize the parameters of a child request while preserving
its graph columns and scores. The tape remains untouched. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM WordRAM.Sep TrialSetup CentroidRoots Fresh.Driver

set_option maxHeartbeats 1800000

variable {N m n M b d w f k A : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    (z : Place) (X : Source G N) (a : Fin M → ℤ) (id : Fin m → Fin M)

theorem enter {st : State} {hf : Heap} (s : Fresh.Settings N b d w)
    (hp : p.HasAt f (headerCode f)) (hA : A ≤ N^d) (hk : 2 ≤ k) (hu : k ≤ N)
    (L : Limits z k m N b A w) (hr : Regs z k n st) (hw : WordsOk w st)
    (ho : Owned w hf (environment z.env z.sg z.sz N b A a *
      Fresh.Driver.input X (fun i => (id i).val) z.mp z.x * tail w z.out) st)
    (flip : Bool) (ω : Bits) :
    ∃ y t, Runs w p ω (.call 6 f Arg.prepare) st .normal y t ∧
      y.pos = st.pos ∧ t ≤ headerTime b w + 81 ∧
      evalArgs w y (Arg.call flip) =
        some (Split.arguments (G := G) (N := N) (z.trial m N b A) (z.scratch m N b A)
          flip b A (k/2) (k-k/2)) ∧
      Owned w hf (pre z X a id b A w * frame (G := G) (N := N) z b A k) y := by
  have hb : z.base m < 2^w := by
    have := L.finish
    unfold Place.finish at this
    omega
  rw [prepare z X a id hb] at ho
  have hd := prepare_eval hr L (Data.before (Raw.view ho).parts.2)
  obtain ⟨hf',hfree,back⟩ := ho.split (Flat.free _ _)
  have hdim := header_meets (x := z.hdr m) s hA
    (by omega : 0 < k/2) (by omega : 0 < k-k/2) (by omega) (by omega)
    (Padded.placed f (headerCode f))
  obtain ⟨y,t,r,hy,hpos,hreg,ht,hheap⟩ := Owned.call_at (x := ()) 6 ω hp (header_no_rand f)
    hdim hw hd (hfree.mono (by
      intro g c hg
      exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hb⟩,hg⟩))
    (fun _ => Flat.mul (Flat.pure _) (Flat.list _ _))
  obtain ⟨h,hh,rest⟩ := hheap
  obtain ⟨rfl,hout⟩ := Assn.pure_mul_apply.mp hh
  have hready : Owned w hf
      (Assn.list (z.hdr m) (TrialParams.output N b A (k/2) (k-k/2)) *
       save (w := w) z X a id b A) y := back ⟨h,hout,rest⟩
  rw [isolate z X a id L.finish] at hready
  have hr' : Regs z k n y := by
    obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := hr
    constructor <;> simp [hreg,e₁,e₂,e₃,e₄,e₅,e₆]
  refine ⟨y,t,hy,hpos,?_,call_eval hr' L flip (Raw.view hready).parts.2 ?_,hready⟩
  · have := Arg.prepare_size
    omega
  · simp [hreg]

end GraphicMI.Ram.ScaledTrial.Node
