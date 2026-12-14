module

public import GraphicMI.Ram.ForestBill

/-! A loop consumes any prefix of a possibly nonuniform sequence of
round charges. Keeping the last round separate makes its flow accessible
to the output and certificate routines. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots LGraph

wram_def loop (go : ℕ)
    (m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,count,div,tmp,flag) {
  for pos in 0 .. count {
    base := go(m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,pos,div,tmp,flag)
    skip
  }
  return base
}

variable {m n N R u i : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}

theorem rank_eq (X : Source G N) (ht : G.SpanningForest T) :
    (X.stage ht).o = (selected G m).card := by
  rw [Side.output_count]
  have hs := selected_spanning G
  exact le_antisymm (G.card_le_of_cuts ht.1 G _ (fun c hc e _ => hs.2 e c hc))
    (G.card_le_of_cuts hs.1 G _ (fun c hc e _ => ht.2 e c hc))

def extend (t : Fin R → ℕ) (i : ℕ) := if h : i < R then t ⟨i,h⟩ else 0

def spent (t : Fin R → ℕ) (i : ℕ) := ∑ j ∈ Finset.range i, extend t j

theorem spent_step (t : Fin R → ℕ) (hi : i < R) :
    spent t (i+1) = spent t i + t ⟨i,hi⟩ := by
  rw [spent,Finset.sum_range_succ,extend,dite_eq_left hi]
  rfl

theorem spent_le (t : Fin R → ℕ) (hi : i ≤ u) : spent t i ≤ spent t u :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

theorem spent_all (t : Fin R → ℕ) : spent t R = ∑ i, t i := by
  rw [spent,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)

structure Limits (N m n r D d j W w u : ℕ) : Prop where
  left : n ≤ 2*m
  right : r ≤ 2*m
  edges : m ≤ N
  small : D ≤ d
  slots : 19 ≤ d
  word : (W+d+1)*Ram.bits N ≤ w
  count : j+3*u+1 ≤ (N+2)^W
  long : 4000 ≤ Ram.bits N

variable {r D d j W w : ℕ} (L : Limits N m n r D d j W w u)

theorem Limits.step {Q : Program} {c t base : ℕ} {I : MinCostFlow.Instance} {xs : List ℕ}
    (h : Limits N m n r D d j W w u)
    (B : Bill Q c D N m t I xs) (hi : i < u) (hb : base ≤ frontier N d (j+3*i)) :
    charge n r m N t + 2000 ≤ t ∧
    start n r m N base + I.encode.length + 2^(wordSize c I.encode+1) + 2 ≤ 2^w ∧
    stop n r m N c I base ≤ frontier N d (j+3*(i+1)) := by
  have hh := h.count
  rw [show j+3*(i+1) = j+3*i+3 by omega]
  exact ⟨B.cost h.left h.right h.long,
    B.place h.left h.right h.edges h.slots h.small h.word hb (by omega)⟩

end GraphicMI.Ram.ForestRound
