module

public import GraphicMI.Ram.RawLayout

/-! The header and both ranks are the only graph-dependent word reads
needed to call the sampled trial. The other columns frame the call. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup TrialDraw CentroidRoots Normalize
open Child (graph vertices initialized)

variable {n r m N b A W : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
  (a : Fin m → ℤ) (x : Addr)

noncomputable def header (N b A : ℕ) :=
  let S := live G H
  let base := x.work m
  Assn.list (x.hdr m) (TrialParams.output N b A 1 1) *
  (base ↦ vertices G S) * (base+1 ↦ vertices H S) *
  (left base m+2*m ↦ (selected (graph G S) S.card).card) *
  (right base m+2*m ↦ (selected (graph H S) S.card).card)

def saved :=
  original G H x * (x.base ↦ 0) * Assn.free (x.base+1) (3*m) *
    Assn.list (x.work m+2) (Restrict.bitmap (live G H))

abbrev Src (D : LGraph (Fin n) (Fin m)) (S : Finset (Fin m)) (N : ℕ) := Source (graph D S) N

variable (X : Src G (live G H) N) (Y : Src H (live G H) N)

noncomputable def sample (b A W : ℕ) :=
  let S := live G H
  PriceLink.samplePre X Y (x.trial m S.card N b A) (x.call m S.card N b A)
    a (Restrict.index S) b A W

theorem sample_flat : Flat (sample G H a x X Y b A W) := by
  dsimp only [sample,PriceLink.samplePre,PriceLink.fixed,PriceLink.columns,CostBuffer.mem]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list

theorem isolate (N b A W : ℕ) (hm : m ≤ N)
    (hw : (x.call m (live G H).card N b A).start < 2^W) :
    initial G H a x N b A W ≤
      ⨆ (X : Src G (live G H) N) (Y : Src H (live G H) N),
        sample G H a x X Y b A W * (header G H x N b A * saved G H x) := by
  let S := live G H
  have hn : S.card ≤ N := (live_le G H).trans hm
  have hl := columns_le G S (left (x.work m) m) (left_loopless G H) hn
  have hr := columns_le H S (right (x.work m) m) (right_loopless G H) hn
  unfold initial
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hl) hr) le_rfl) le_rfl) ?_
  rw [Assn.mul_iSup,Assn.iSup_mul,Assn.iSup_mul,Assn.iSup_le_iff']
  intro Y
  rw [Assn.mul_iSup,Assn.iSup_mul,Assn.iSup_mul,Assn.iSup_mul,Assn.iSup_le_iff']
  intro X
  refine Assn.le_iSup_of X (Assn.le_iSup_of Y ?_)
  rw [split_tail x hw]
  dsimp only [sample,PriceLink.samplePre,PriceLink.setupHeap,Addr.trial]
  rw [pair_alloc]
  apply le_of_eq
  dsimp only [PriceLink.fixed,PriceLink.columns,Addr.call,Addr.seed,trialPtr,Normalize.columns,
    saved,header,S]
  ac_rfl

end GraphicMI.Ram.Raw
