module

public import GraphicMI.Ram.AssembleBound
public import GraphicMI.Ram.ReductionTrial

/-! Every recorded call can begin at the sparse matrices. The larger
entry point fits in the very same time charged by the trial transcript. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM WordRAM.Sep LGraph CentroidRoots FlowDriver

set_option synthInstance.maxSize 8192

variable {p Q : Program} {c D N n r m w k l f time : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} {L : Side G T N} {R : Side H U N}

theorem PairRun.assembled {a : Fin m → ℤ}
    (h : PairRun Q c D k l L R a time)
    (hp : p.HasAt f (assembly Q c f)) (hw : Room N m w) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (z : ℕ × ℕ) :
    let Z := L.pair R
    let xs := values Z.order (Z.net k l a) Q c D N
    Meets w p f ((assembledPairSpec L R (negCosts a z) k l w c xs).withCost fun _ _ => 900*(time/1001)) := by
  intro Z xs
  let P := Z.net k l a
  obtain ⟨⟨t,ht,rfl⟩,_⟩ := h
  let out := P.output Z.order.nodes Z.order.arcs (answer Z.order P Q c D N).flow
  have actual (x y : ℕ) :
      Hosted Q c D N [] (pairData L R (negCosts a z) k l x y) out t ∧
      Readback (pairData L R (negCosts a z) k l x y) out xs := by
    have he : Z.order.instanceOf P = pairData L R (negCosts a z) k l x y :=
      L.pair_exact R _ _ z k l a
    rw [← he]
    exact ⟨ht.1,P.output_readback _ _ (answer Z.order P Q c D N).optimal.1.1⟩
  have ha := pair_assembled L R (negCosts a z) k l (xs := xs)
    (t := pairBuildTime m L.o L.g R.o R.g + t + 50) hp hw hn hr
    (fun x y => solvePair_meets (blocks hp).2 (actual x y).1 (actual x y).2 le_rfl hlo hhi)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 1001)]
  exact ha.withCost_mono fun _ _ => assembly_pair_time (actual 0 0).1 hn hr
    (enough_bits hw.wide hhi)

theorem SplitRun.assembled {s : ScaledState G G} {L : Side G s.1.val N} {R : Side G s.2.val N}
    {a : Fin m ⊕ Fin m → ℤ} (h : SplitRun Q c D k l s L R a time)
    (hp : p.HasAt f (assembly Q c f)) (hw : Room N m w) (hn : n ≤ 2*m)
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (z z' : ℕ × ℕ) :
    let Z := L.split (s := s) R
    let xs := values Z.order (Z.net k l a) Q c D N
    Meets w p (f+1) ((assembledSplitSpec L R (negCosts (a ∘ Sum.inl) z)
      (negCosts (a ∘ Sum.inr) z') k l w c xs).withCost fun _ _ => 900*(time/1001)) := by
  intro Z xs
  let P := Z.net k l a
  let C := negCosts (a ∘ Sum.inl) z
  let E := negCosts (a ∘ Sum.inr) z'
  obtain ⟨⟨t,ht,rfl⟩,_⟩ := h
  let out := P.output Z.order.nodes Z.order.arcs (answer Z.order P Q c D N).flow
  have actual (x y : ℕ) :
      Hosted Q c D N [] (splitData L R C E k l x y) out t ∧
      Readback (splitData L R C E k l x y) out xs := by
    have he : Z.order.instanceOf P = splitData L R C E k l x y :=
      L.split_exact (s := s) R _ _ z z' k l a
    rw [← he]
    exact ⟨ht.1,P.output_readback _ _ (answer Z.order P Q c D N).optimal.1.1⟩
  have ha := split_assembled L R C E k l (xs := xs)
    (t := splitBuildTime m L.o L.g R.o R.g + t + 50) hp hw hn
    (fun x y => solveSplit_meets (blocks hp).2 (actual x y).1 (actual x y).2 le_rfl hlo hhi)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 1001)]
  exact ha.withCost_mono fun _ _ => assembly_split_time (actual 0 0).1 hn
    (enough_bits hw.wide hhi)

end GraphicMI.Ram.Reduction
