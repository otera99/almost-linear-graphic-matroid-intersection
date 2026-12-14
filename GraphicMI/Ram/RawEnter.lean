module

public import GraphicMI.Ram.RawClose
public import GraphicMI.Ram.RawEval
public import WordRAM.ProbRuns

/-! The prologue is deterministic. In particular, both compact sources
are fixed before considering any values of the sampling stream. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup Normalize

variable {n r m N b A W d f : ℕ} {p : Program} {hf : Heap} {st : State}
  (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)

noncomputable def entering (X : Src G (live G H) N) (Y : Src H (live G H) N) (b A W : ℕ) :=
  sample G H a x X Y b A W * (header G H x N b A * saved G H x)

structure Prepared (X : Src G (live G H) N) (Y : Src H (live G H) N)
    (b A W : ℕ) (p : Program) (f : ℕ) (hf : Heap) (st z : State) (k : ℕ) : Prop where
  run : ∀ ω, Runs W p ω (.call 11 f Arg.entry) st .normal z k
  pos : z.pos = st.pos
  regs : Regs m (live G H).card N b A x z
  time : k ≤ launchCost m (live G H).card b W + 12
  heap : Owned W hf (entering G H a x X Y b A W) z

set_option maxHeartbeats 1400000 in
theorem enter (hp : p.HasAt f (launchCode f))
    (hN : 2 ≤ N) (hm : m ≤ N) (hA : A ≤ N^d) (hW : TrialParams.width N b d ≤ W)
    (hw : 36 < 2^W) (hstart : (x.call m (live G H).card N b A).start < 2^W)
    (hword : WordsOk W (startState (x.args m N b A) st.mem st.pos))
    (hmem : Owned W hf (before G H a x W) st) :
    ∃ (X : Src G (live G H) N) (Y : Src H (live G H) N), ∃ z k,
      Prepared G H a x X Y b A W p f hf (startState (x.args m N b A) st.mem st.pos) z k := by
  let s := startState (x.args m N b A) st.mem st.pos
  have hx : x.seed m < 2^W := by dsimp only [Addr.call] at hstart; omega
  have hpre : Owned W hf ((launchSpec G H a x N b A W).pre () (x.args m N b A)) s :=
    hmem.mono (by intro g c hg; exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hx⟩,hg⟩)
  have hi : evalArgs W s Arg.entry = some (x.args m N b A) := rfl
  obtain ⟨z,k,y,hr,hpos,hreg,ht,hpost⟩ := Owned.call_at 11 (fun _ => false) hp (no_rand _)
    (launch_meets G H a x hN hA hW hw (Padded.placed _ _)) hword hi hpre (launch_flat G H a x _)
  obtain ⟨g,hg,hdis,hinc,hok⟩ := hpost
  obtain ⟨⟨_,rfl⟩,hh⟩ := Assn.pure_mul_apply.mp hg
  have hh' := isolate G H a x N b A W hm hstart g 0 hh
  simp only [Assn.iSup_apply] at hh'
  obtain ⟨X,Y,hxy⟩ := hh'
  refine ⟨X,Y,z,k,fun ω => hr.congr_bits ?_,hpos,?_,?_,g,hxy,hdis,hinc,hok⟩
  · intro i h h'
    omega
  · constructor <;> rw [hreg] <;> rfl
  · rw [Arg.entry_size] at ht
    omega

end GraphicMI.Ram.Raw
