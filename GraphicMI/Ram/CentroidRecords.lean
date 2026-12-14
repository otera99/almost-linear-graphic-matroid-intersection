module

public import GraphicMI.Ram.CentroidAdapter

/-!
# Exact edge records of the three centroid trial builders

The ordinary and scaled pair have the same addressing scheme. In a
split, a prefix of size m+1 leaves space for the choice nodes and sink.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Side

open LGraph

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)

def rows (d off : ℕ) (rev : Bool) :=
  GateOrder.sections m L.o L.g d N off rev L.wiring.entry L.wiring.exit L.wiring.up

def pairRecords (k l : ℕ) (a : Fin m → ℤ) :=
  L.rows k 0 true ++ (R.rows l L.order.n false ++
    (List.ofFn (fun i : Fin m => arcRow (1+i) (L.order.n+(1+i)) 1 (-a i)) ++
      [arcRow L.order.n 0 N 0]))

theorem pair_rows (k l : ℕ) (a : Fin m → ℤ) :
    let Z := L.pair R
    ((Z.net k l a).toInstance Z.order.nodes Z.order.arcs).edges = L.pairRecords R k l a := by
  have he := CodeOrder.pair_rows (Equiv.refl _) L.order R.order
    (L.shape.gates.network k N) (R.shape.gates.network l N) N a
  rw [L.sections,R.sections] at he
  exact he

def splitRecords (k l : ℕ) (a : Fin m ⊕ Fin m → ℤ) :=
  List.ofFn (fun i : Fin m => arcRow m i 1 0) ++
    ((L.rows k (m+1) false ++ (R.rows l (m+1+L.order.n) false ++
      [arcRow (m+1) (m+1+L.order.n) N 0])) ++
    ((List.ofFn (fun i : Fin m => arcRow i (m+1+(1+i)) 1 (-a (.inl i))) ++
      List.ofFn (fun i : Fin m => arcRow i (m+1+L.order.n+(1+i)) 1 (-a (.inr i)))) ++
      [arcRow (m+1+L.order.n) m N 0]))

theorem two_rows {s : ScaledState G H} (L : Side G s.1.val N) (R : Side H s.2.val N)
    (k l : ℕ) (a : Fin m → ℤ) :
    let Z := L.two (s := s) R
    ((Z.tables.net k l a).toInstance Z.order.nodes Z.order.arcs).edges = L.pairRecords R k l a :=
  L.pair_rows R k l a

theorem split_rows {s : ScaledState G G} (L : Side G s.1.val N) (R : Side G s.2.val N)
    (k l : ℕ) (a : Fin m ⊕ Fin m → ℤ) :
    let Z := L.split (s := s) R
    ((Z.net k l a).toInstance Z.order.nodes Z.order.arcs).edges = L.splitRecords R k l a := by
  have he := CodeOrder.split_rows (Equiv.refl _) L.order R.order
    (L.shape.gates.network k N) (R.shape.gates.network l N) N a
  rw [L.sections,R.sections] at he
  exact he

end GraphicMI.Ram.CentroidRoots.Side
