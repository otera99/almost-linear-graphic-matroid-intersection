module

public import GraphicMI.Ram.RoundSplit
public import GraphicMI.Ram.RoundBudget

/-! A shared procedure list for all three types of rounds, at the
same time bound charged by the trial transcripts. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM CentroidRoots LGraph Reduction FlowDriver MinCostFlow

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

def rounds (Q : Program) (c f : ℕ) : List Stmt :=
  [roundPair (f+21) (f+2),roundSplit (f+22) (f+2)] ++ block Q c (f+2)

variable {p Q : Program} {n r m N f w c D k l t i j : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U S P : Finset (Fin m)} {L : Side G T N} {R : Side H U N}
    (hp : p.HasAt f (rounds Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)

include hp

theorem inner : p.HasAt (f+2) (block Q c (f+2)) := tail_at hp

include hlo hhi

theorem fromPair (hw : Room N m w) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hk : k ≤ N) (hl : l ≤ N) {a : Fin m → ℤ} (z : ℕ × ℕ)
    (h : PairRun Q c D k l L R a t)
    (hu : let Z := L.pair R
          let xs := values Z.order (Z.net k l a) Q c D N
          Meets w p (f+2) ((bothSpec L R xs k l i j 0 S P w).withCost fun _ _ =>
            total m L.o L.g R.o R.g k l)) :
    let Z := L.pair R
    let xs := values Z.order (Z.net k l a) Q c D N
    Meets w p f ((roundPairSpec L R (negCosts a z) k l i j S P w c xs).withCost fun _ _ => 910*(t/1001)) := by
  intro Z xs
  have ha := h.assembled (linked (inner hp)).2.2 hw hn hr hlo hhi z
  have hx := roundPair_meets L R (negCosts a z) k l hw.wide (assembleP := f+21)
    (updateP := f+2) hp.head ha hu
  apply hx.withCost_mono
  intro _ _
  obtain ⟨t₀,h₀,rfl⟩ := h.1
  have he : Z.order.instanceOf (Z.net k l a) = pairData L R (negCosts a z) k l 0 0 :=
    L.pair_exact R _ _ z k l a
  exact cost h₀.1 (by rw [he]; exact le_rfl) (enough_bits hw.wide hhi) hk hl

theorem fromSplit (hw : Room N m w) (hn : n ≤ 2*m)
    (hk : k ≤ N) (hl : l ≤ N) {s : ScaledState G G} {L : Side G s.1.val N} {R : Side G s.2.val N}
    {a : Fin m ⊕ Fin m → ℤ} (z z' : ℕ × ℕ) (h : SplitRun Q c D k l s L R a t)
    (hu : let Z := L.split (s := s) R
          let xs := values Z.order (Z.net k l a) Q c D N
          Meets w p (f+2) ((bothSpec L R xs k l i j 1 S P w).withCost fun _ _ =>
            total m L.o L.g R.o R.g k l)) :
    let Z := L.split (s := s) R
    let xs := values Z.order (Z.net k l a) Q c D N
    Meets w p (f+1) ((roundSplitSpec L R (negCosts (a ∘ Sum.inl) z)
      (negCosts (a ∘ Sum.inr) z') k l i j S P w c xs).withCost fun _ _ => 910*(t/1001)) := by
  intro Z xs
  have ha := h.assembled (linked (inner hp)).2.2 hw hn hlo hhi z z'
  have hx := roundSplit_meets L R _ _ k l hw.wide (assembleP := f+22)
    (updateP := f+2) (hp.get (i := 1) (by simp [rounds])) ha hu
  apply hx.withCost_mono
  intro _ _
  obtain ⟨t₀,h₀,rfl⟩ := h.1
  have he : Z.order.instanceOf (Z.net k l a) =
      splitData L R (negCosts (a ∘ Sum.inl) z) (negCosts (a ∘ Sum.inr) z') k l 0 0 :=
    L.split_exact (s := s) R _ _ z z' k l a
  exact cost h₀.1 (by rw [he]; exact Nat.le_add_left _ (m+1)) (enough_bits hw.wide hhi) hk hl

end GraphicMI.Ram.Project
