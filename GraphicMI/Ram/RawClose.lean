module

public import GraphicMI.Ram.RawCommit
public import GraphicMI.Ram.RawLaunch

/-! Transfer the sampled result to the final deterministic call.
Discarded private arrays all precede the returned free tail. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup CentroidRoots Normalize
open Child (graph vertices)

variable {n r m N b A W last : ℕ} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)
  (X : Src G (live G H) N) (Y : Src H (live G H) N)
  (τ : AlgorithmTape (Fin (live G H).card) N b A)
  (C : Option (Certified (Fin (live G H).card)))

noncomputable def rest :=
  let S := live G H
  let v := x.trial m S.card N b A
  let u := x.call m S.card N b A
  PriceLink.columns X Y u (a ∘ Restrict.index S) *
  (negCosts (perturb (a ∘ Restrict.index S) N τ.1) (v.first S.card)).mem *
  Assn.list (v.base+S.card) (TrialDraw.classes τ.2) *
  Assn.list v.labels (Perturb.indices (Restrict.index S)) *
  Assn.list v.src (TrialSetup.initial (selected (graph G S) S.card)) *
  Assn.list v.src' (TrialSetup.initial (selected (graph H S) S.card)) *
  Assn.list v.base (TrialDraw.values τ.1) *
  header G H x N b A

noncomputable def received (W last : ℕ) :=
  PriceLink.samplePost X Y (x.trial m (live G H).card N b A)
    (x.call m (live G H).card N b A) a (Restrict.index (live G H)) τ W C last *
      (header G H x N b A * saved G H x)

set_option maxHeartbeats 1500000 in
theorem regroup (W last : ℕ) :
    received G H a x X Y τ C W last =
      closing G H a x C N b A W last * rest G H a x X Y τ := by
  dsimp only [received,PriceLink.samplePost,PriceLink.done,PriceLink.retained,
    TrialSetup.input,Raw.input,saved,closing,rest,Addr.trial,Ptr.pack,trialPtr]
  ac_rfl

theorem closing_flat : Flat (closing G H a x C N b A W last) := by
  dsimp only [closing,input,original]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list

theorem commit_flat (args : List ℕ) (y : ℕ) :
    Flat ((commitSpec G H a x C N b A W last).post () args y) := by
  dsimp only [commitSpec,after,input,original]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure

theorem launch_flat (args : List ℕ) (y : ℕ) :
    Flat ((launchSpec G H a x N b A W).post () args y) := by
  dsimp only [launchSpec,initial,original,TrialSetup.input,Child.initialized,CostBuffer.mem,
    Child.rootsAt]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
    (apply Flat.sup; intro)

theorem next_free {k : ℕ} {hf : Heap} {st : State} {R : Option (Certified (Fin m))}
    (h : Owned W hf (after G H a x W A k R) st) (hw : x.base < 2^W) : x.base < k := by
  by_contra! hle
  have hi : x.base-k < (List.replicate (2^W-k) (0:ℕ)).length := by simp; omega
  have hx := h
  unfold after Assn.free at hx
  rw [Assn.list_eq_mid hi,Nat.add_sub_of_le hle] at hx
  obtain ⟨_,⟨_,_,_,_,hd,_,_,⟨_,_,_,_,_,rfl,_,⟨_,_,_,_,_,rfl,_,_,⟨rfl,_⟩⟩,_⟩,
    ⟨_,_,_,_,_,rfl,_,⟨rfl,_⟩,_⟩⟩,_⟩ := hx
  have hd' := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd).1).2
  have hd'' := (Heap.disjoint_union_right.mp hd').1
  simp [Heap.disjoint_single_left] at hd''

end GraphicMI.Ram.Raw
