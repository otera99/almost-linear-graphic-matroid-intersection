module

public import GraphicMI.Ram.CentroidCharge
public import GraphicMI.Ram.NetworkOrder
public import GraphicMI.CentroidScaledPolicy

/-!
# Using the sparse matrix in all three trial builders

The same gate and label permutations are used in the solver table, the
decoder and the Euler update. Closing the routing network just appends
the input labels after its arc array.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} {f : Vector ℕ m}

/-- A single compact side, with reusable roots. -/
structure Source (G : LGraph (Fin n) (Fin m)) (N : ℕ) where
  roots : ℕ → ℕ
  valid : Valid G roots
  loopless : G.Loopless
  compact : n ≤ 2*m
  size : Fintype.card (Fin m) ≤ N

/-- The semantic definition of the current mask. It is supplied initially
by the forest RAM and subsequently by the two-pass exchange update. -/
def bits (T : Finset (Fin m)) : Vector ℕ m := Vector.ofFn fun e => if e ∈ T then 1 else 0

theorem lists_bits (T : Finset (Fin m)) : Lists (bits T) T := by
  intro e
  simp [treeLabels,bits]

theorem bits_initial (G : LGraph (Fin n) (Fin m)) :
    bits (selected G m) = mask G := rfl

theorem bits_support (z : Vector Bool m) :
    bits (ExchangeMask.support (Equiv.refl _) z) = z.map Bool.toNat := by
  ext i hi
  have hm : (⟨i,hi⟩ : Fin m) ∈ ExchangeMask.support (Equiv.refl _) z ↔ z[i] = true := by
    rw [ExchangeMask.support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl
  simp only [bits,Vector.getElem_ofFn,Vector.getElem_map]
  rw [if_congr hm rfl rfl]
  cases z[i] <;> rfl

structure Side (G : LGraph (Fin n) (Fin m)) (T : Finset (Fin m)) (N : ℕ) where
  tree : TreeCuts G T
  shape : tree.Arrangement N
  flags : Vector ℕ m
  matrix : Matrix n m N
  listed : Lists flags T
  matchesRows : Matches shape matrix

namespace Side

variable (L : Side G T N) (R : Side H U N)

def o := (treeLabels L.flags).length
def g := (gateList L.matrix).length

def wiring : Wiring m L.o L.g := L.matchesRows.wiring L.listed

def scene : Scene G T N := ⟨L.tree,L.shape,branchId m⟩

def order := GateOrder.order (Equiv.refl (Fin m)) L.listed.outputs L.matchesRows.gates

def indexed : IndexedScene G T N where
  toScene := L.scene
  q := m
  n := L.order.n
  m := L.order.m + m
  labels := Equiv.refl _
  nodes := L.order.nodes
  arcs := IndexOrder.cat L.order.arcs (Equiv.refl _)

theorem output_count : L.o = T.card := L.listed.outputs_eq

theorem gate_count : L.g ≤ (1 + Nat.clog 2 (2*N)) * T.card :=
  L.matchesRows.gates_le

theorem sections (d M off : ℕ) (rev : Bool) :
    routingRows L.order (L.shape.gates.network d M) off rev =
    GateOrder.sections m L.o L.g d M off rev L.wiring.entry L.wiring.exit L.wiring.up :=
  L.matchesRows.sections L.listed d M off rev

theorem tag (flow : L.scene.Arc → ℕ) (i : Fin m) :
    (columns G L.flags L.matrix).tag i (Gates.firstSide flow i) = (L.scene.tag flow i).val :=
  L.matchesRows.dense_tag _ _ _

def pair : PairTables G H T U N :=
  ⟨L.scene,R.scene,CodeOrder.paired (Equiv.refl _) L.order R.order⟩

def two {s : ScaledState G H} (L : Side G s.1.val N) (R : Side H s.2.val N) :
    PairIndexed s N :=
  ⟨L.indexed,R.indexed,CodeOrder.paired (Equiv.refl _) L.order R.order⟩

def split {s : ScaledState G G} (L : Side G s.1.val N) (R : Side G s.2.val N) :
    SplitIndexed s N :=
  ⟨L.indexed,R.indexed,CodeOrder.split (Equiv.refl _) L.order R.order⟩

end Side

namespace Source

variable (D : Source G N) (E : Source H N)

noncomputable def prepare (ht : G.SpanningForest T) (hf : Lists f T) : Side G T N :=
  let P := G.treeCuts ht
  let hn := T.card_le_univ.trans D.size
  ⟨P,(chooseOrder G hf).arrange P D.loopless hn,f,assemble G (table n D.roots) f N,
    hf,D.valid.matches P hf D.loopless hn⟩

noncomputable def stage (ht : G.SpanningForest T) : Side G T N :=
  D.prepare ht (lists_bits T)

theorem start : D.stage (selected_spanning G) =
    D.prepare (selected_spanning G) (show Lists (mask G) (selected G m) from treeLabels_mem G) :=
  rfl

theorem update (z : Vector Bool m)
    (ht : G.SpanningForest (ExchangeMask.support (Equiv.refl _) z)) :
    (D.stage ht).flags = z.map Bool.toNat := bits_support z

theorem scans_le (ht : G.SpanningForest T) :
    totalScans G (table n D.roots) (D.stage ht).flags N ≤
      152 * (1 + Nat.clog 2 (2*N)) * (m+1) :=
  D.valid.totalScans_le (G.treeCuts ht) (lists_bits T) D.compact N

noncomputable def ordinary : PairTables.Build G H N :=
  fun _ _ _ ht hu => (D.stage ht).pair (E.stage hu)

noncomputable def paired : PairIndexed.Build G H N :=
  fun _ s => Side.two (s := s) (D.stage s.1.property) (E.stage s.2.property)

noncomputable def split : SplitIndexed.Build G N :=
  fun _ s => Side.split (s := s) (D.stage s.1.property) (D.stage s.2.property)

end Source

end GraphicMI.Ram.CentroidRoots
