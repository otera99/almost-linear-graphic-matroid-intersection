module

public import GraphicMI.Ram.PackingRootLaunch
public import GraphicMI.Ram.PackingRootFrame
public import GraphicMI.Ram.PackingRootArgs

/-! Prepare the deterministic state immediately preceding the pair call. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup Normalize
open Raw (Addr Src)

variable {n r m N b A k l W d f env ans dst : ℕ} {p : Program} {hf : Heap} {st : State}
  (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)

theorem launch_flat (vs : List ℕ) (y : ℕ) :
    Flat ((launchSpec G H a x N b A k l W).post () vs y) := by
  dsimp only [launchSpec,initial,Raw.input,Raw.original,Child.initialized,Child.rootsAt]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
    (apply Flat.sup; intro)

theorem entry_eval
    (hr : st.regs = argRegs (args x m N b A k l env ans dst)) :
    evalArgs W st Arg.entry = some (entryArgs x m N b A k l) := by
  cases st
  simp only at hr
  subst_vars
  rfl

set_option maxHeartbeats 1500000 in
theorem enter (ω : Bits) (s : Fresh.Settings N b d W) (hA : A ≤ N^d)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)
    (hw : 36 < 2^W) (hp : p.HasAt f (launchCode f))
    (hm : m ≤ N) (hstart : (callAddr x m (live G H).card N b A).start < 2^W)
    (hword : WordsOk W st) (hr : st.regs = argRegs (args x m N b A k l env ans dst))
    (hmem : Owned W hf (Raw.before G H a x W) st) :
    ∃ (X : Src G (live G H) N) (Y : Src H (live G H) N), ∃ z t,
      Runs W p ω (.call 16 f Arg.entry) st .normal z t ∧
      z.pos = st.pos ∧ Regs m (live G H).card N b A k l env ans dst x z ∧
      t ≤ launchCost m (live G H).card b W + 14 ∧
      Owned W hf (sample G H a x X Y b A W * rest G H x N b A k l) z := by
  have hx : seed x m < 2^W := by dsimp only [callAddr] at hstart; omega
  have hpre : Owned W hf ((launchSpec G H a x N b A k l W).pre () (entryArgs x m N b A k l)) st :=
    hmem.mono (by intro g c hg; exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hx⟩,hg⟩)
  obtain ⟨z,t,y,hcall,hpos,hreg,ht,hpost⟩ := Owned.call_at 16 ω hp (no_rand _)
    (launch_meets G H a x s hA hk hl uk ul hw (Padded.placed _ _)) hword
    (entry_eval x hr) hpre (launch_flat G H a x _)
  obtain ⟨g,hg,hdis,hinc,hok⟩ := hpost
  obtain ⟨rfl,hh⟩ := Assn.pure_mul_apply.mp hg
  have hh' := isolate G H a x N b A k l W hm hstart g 0 hh
  simp only [Assn.iSup_apply] at hh'
  obtain ⟨X,Y,hxy⟩ := hh'
  rw [hr] at hreg
  refine ⟨X,Y,z,t,hcall,hpos,hreg,?_,g,hxy,hdis,hinc,hok⟩
  rw [Arg.entry_size] at ht
  omega

end GraphicMI.Ram.PackingRoot
