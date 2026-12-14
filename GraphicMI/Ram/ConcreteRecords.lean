module

public import GraphicMI.Ram.CentroidRecords
public import GraphicMI.Ram.SplitArcs

/-! Identification of the arc-writer output with the instances of the
three centroid reductions. The address arguments are arbitrary. -/

@[expose] public section
namespace GraphicMI.Ram
open MinCostFlow LGraph

variable {m o g h j : ℕ}

def circulationRows (n : ℕ) (es : List Edge) : Instance :=
  ⟨n, es, List.replicate n 0⟩

def pairInstance (L : SideBuffer m o g) (R : SideBuffer m h j) (C : CostBuffer m)
    (k l M : ℕ) :=
  circulationRows (sideSize m o g + sideSize m h j) (pairEdges L R C k l M)

def splitInstance (L : SideBuffer m o g) (R : SideBuffer m h j) (C D : CostBuffer m)
    (k l M : ℕ) :=
  circulationRows (m+1+(sideSize m o g + sideSize m h j)) (splitEdges L R C D k l M)

structure SideAddr where
  s : ℕ
  t : ℕ
  u : ℕ
  v : ℕ

def negCosts (a : Fin m → ℤ) (z : ℕ × ℕ) : CostBuffer m :=
  ⟨fun i => -a i, z.1, z.2⟩

namespace CentroidRoots.Side

variable {n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)

def buffer (p : SideAddr) : SideBuffer m L.o L.g := ⟨L.wiring,p.s,p.t,p.u,p.v⟩

theorem pair_exact (p q : SideAddr) (z : ℕ × ℕ) (k l : ℕ) (a : Fin m → ℤ) :
    let Z := L.pair R
    (Z.net k l a).toInstance Z.order.nodes Z.order.arcs =
    pairInstance (L.buffer p) (R.buffer q) (negCosts a z) k l N := by
  have he := L.pair_rows R k l a
  dsimp only at he ⊢
  unfold CostNetwork.toInstance at he ⊢
  dsimp only at he
  rw [he]
  simp only [pairInstance,circulationRows,pairEdges,doubleRows,buffer,negCosts,
    CostBuffer.lastRows,CostBuffer.labels,pairRecords,rows,Wiring.rows,
    zero_add,List.append_assoc]
  rfl

theorem two_exact {s : ScaledState G H} (L : Side G s.1.val N) (R : Side H s.2.val N)
    (p q : SideAddr) (z : ℕ × ℕ) (k l : ℕ) (a : Fin m → ℤ) :
    let Z := L.two (s := s) R
    (Z.tables.net k l a).toInstance Z.order.nodes Z.order.arcs =
    pairInstance (L.buffer p) (R.buffer q) (negCosts a z) k l N :=
  L.pair_exact R p q z k l a

theorem split_exact {s : ScaledState G G} (L : Side G s.1.val N) (R : Side G s.2.val N)
    (p q : SideAddr) (z w : ℕ × ℕ) (k l : ℕ) (a : Fin m ⊕ Fin m → ℤ) :
    let Z := L.split (s := s) R
    (Z.net k l a).toInstance Z.order.nodes Z.order.arcs =
    splitInstance (L.buffer p) (R.buffer q) (negCosts (a ∘ Sum.inl) z)
      (negCosts (a ∘ Sum.inr) w) k l N := by
  have he := L.split_rows (s := s) R k l a
  dsimp only at he ⊢
  unfold CostNetwork.toInstance at he ⊢
  dsimp only at he
  rw [he]
  have pl : plainRow m m 0 0 1 1 = fun i : Fin m => arcRow m i 1 0 := by
    funext i
    simp [plainRow]
  have lab (b : ℕ) (f : Fin m → ℤ) :
      labelRow 0 b f = fun i : Fin m => arcRow i (b+(1+i)) 1 (f i) := by
    funext i
    simp [labelRow]
  simp only [splitInstance,circulationRows,splitEdges,doubleRows,buffer,negCosts,
    CostBuffer.lastRows,CostBuffer.labels,lab,pl,splitRecords,rows,Wiring.rows,
    List.append_assoc]
  rfl

end CentroidRoots.Side
end GraphicMI.Ram
