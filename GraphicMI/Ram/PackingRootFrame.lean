module

public import GraphicMI.Ram.PackingRootLayout

/-! Frame the original endpoint columns around the sampled pair and
retain both the original signed scores and the unused arena. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup TrialDraw Normalize
open Child (graph vertices initialized)
open Raw (Addr Src)

variable {n r m N b k l A W last : ℕ} (G : LGraph (Fin n) (Fin m))
    (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)
    (X : Src G (live G H) N) (Y : Src H (live G H) N)

noncomputable def rest (N b A k l : ℕ) := header G H x N b A k l *
  Raw.original G H x * Assn.list (work x+2) (Restrict.bitmap (live G H))

noncomputable def sample (b A W : ℕ) :=
  let S := live G H
  ScaledTrial.Pair.pre X Y (trial x m S.card N b A) (callAddr x m S.card N b A)
    (-a) (Restrict.index S) b A W

theorem sample_flat : Flat (sample G H a x X Y b A W) := by
  dsimp only [sample,ScaledTrial.Pair.pre,ScaledTrial.Pair.fixed,ScaledTrial.Pair.columns,
    pairInput,TrialSetup.input]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list

set_option maxHeartbeats 1600000 in
theorem isolate (N b A k l W : ℕ) (hm : m ≤ N)
    (hw : (callAddr x m (live G H).card N b A).start < 2^W) :
    initial G H a x N b A k l W ≤
      ⨆ (X : Src G (live G H) N) (Y : Src H (live G H) N),
        sample G H a x X Y b A W * rest G H x N b A k l := by
  let S := live G H
  have hn : S.card ≤ N := (live_le G H).trans hm
  have hl := columns_le G S (left (work x) m) (left_loopless G H) hn
  have hr := columns_le H S (right (work x) m) (right_loopless G H) hn
  unfold initial
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl hl) hr) le_rfl) ?_
  rw [Assn.mul_iSup,Assn.iSup_mul,Assn.iSup_le_iff']
  intro Y
  rw [Assn.mul_iSup,Assn.iSup_mul,Assn.iSup_mul,Assn.iSup_le_iff']
  intro X
  refine Assn.le_iSup_of X (Assn.le_iSup_of Y ?_)
  rw [split_tail x hw]
  dsimp only [sample,ScaledTrial.Pair.pre,trial]
  rw [pair_alloc]
  apply le_of_eq
  dsimp only [ScaledTrial.Pair.fixed,ScaledTrial.Pair.columns,callAddr,ptr,TrialSetup.input,
    Raw.input,Normalize.columns,rest,header,S]
  ac_rfl

variable (I : Finset (Fin (live G H).card))

def name (i : Fin (live G H).card) := (Restrict.index (live G H) i).val

noncomputable def output (N b A W last : ℕ) :=
  let S := live G H
  Raw.input G H a x *
    Child.both (graph G S) (graph H S) I I (name G H) (callAddr x m S.card N b A).out *
    Assn.free last (2^W-last)

theorem output_flat : Flat (output G H a x I N b A W last) := by
  dsimp only [output,Raw.input,Raw.original,Child.both,Child.ready,Child.initialized,Child.rootsAt]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
    (apply Flat.sup; intro)

theorem take_output {st : State} {hf : Heap} (ho : Owned W hf
    (ScaledTrial.Pair.output (G := graph G (live G H)) (H := graph H (live G H))
      (trial x m (live G H).card N b A) (callAddr x m (live G H).card N b A)
      (-a) (Restrict.index (live G H)) I W last * rest G H x N b A k l) st) :
    Owned W hf (output G H a x I N b A W last) st := by
  let spare := header G H x N b A k l * Assn.list (work x+2) (Restrict.bitmap (live G H))
  apply Raw.discard (P := output G H a x I N b A W last) (Q := spare) _ (output_flat G H a x I)
  apply ho.mono
  apply le_of_eq
  dsimp only [ScaledTrial.Pair.output,ScaledTrial.Pair.profits,trial,Ptr.pack,ptr,
    output,Raw.input,rest,spare]
  rw [show name G H = (fun i => (Restrict.index (live G H) i).val) from rfl]
  ac_rfl

end GraphicMI.Ram.PackingRoot
