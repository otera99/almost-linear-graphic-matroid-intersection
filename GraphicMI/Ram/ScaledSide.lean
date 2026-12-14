module

public import GraphicMI.Ram.ScaledExchange
public import GraphicMI.Ram.WiringExchange

/-!
# Exchange on the numbered side of an actual centroid scene

The source, target and closed-load arrays come from the projection of the
solver output. The remaining columns come directly from the sparse gate pass.
The result bitmap uses exactly the same order as `IndexedScene.advance`.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Side

open WordRAM WordRAM.Sep LGraph TreeCuts Search.Indexed Sparse

set_option synthInstance.maxSize 8192

variable {n m N w d : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (L : Side G T N) (F : Finset (Fin m)) (f : L.scene.Arc → ℕ)
  (hd : 0 < d) (i : Fin (2*d*classBudget N))

theorem mask_bits (z : Vector Bool m) :
    Exchange.mask (Equiv.refl _) z =
      (bits (ExchangeMask.support (Equiv.refl _) z)).toList := by
  rw [bits_support]
  apply List.ext_getElem
  · simp
  intro j hj hj'
  simp only [Exchange.mask, Exchange.bitList,Euler.table,List.getElem_ofFn,
    Vector.getElem_toList,Vector.getElem_map]
  rfl

theorem mask_encode (S : Finset (Fin m)) :
    Exchange.mask (Equiv.refl _) (ExchangeMask.encode (Equiv.refl _) S) = (bits S).toList := by
  rw [mask_bits,ExchangeMask.support_encode]

def exchangeData (ta tb ea eb up out : ℕ) :=
  Assn.list ta (L.tagList false) * Assn.list tb (L.tagList true) *
  Assn.list ea ((L.wiring.starts false).map optIndex) *
  Assn.list eb ((L.wiring.starts true).map optIndex) *
  Assn.list up (L.wiring.parents.map optIndex) *
  Assn.list out ((Prefix.kept (edge L.matrix) (cells n N)).map
    (GateScan.unbias (edge L.matrix)))

theorem exchangeData_eq (ta tb ea eb up out : ℕ) :
    L.exchangeData ta tb ea eb up out =
      ScaledExchange.fixed (Equiv.refl _) L.matchesRows.gates (L.shape.layout (branchId m))
        ta tb ea eb up out := by
  rw [exchangeData,L.exchange_tags,L.exchange_tags,L.exchange_entries,L.exchange_entries,
    L.exchange_up,L.gateLabels]
  rfl

noncomputable def afterLoads :=
  ScaledExchange.loads (Equiv.refl _) L.listed.outputs L.matchesRows.gates
    (ScaledExchange.sampled (Equiv.refl _) L.listed.outputs L.matchesRows.gates f
      (fun e => decide (e ∈ F)) hd i L.shape.gates)

def exchangeSpec (d i w : ℕ) (S : Finset (Fin m)) (ys : List ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (ta : ℕ) (tb : ℕ) (ea : ℕ) (eb : ℕ)
      (up : ℕ) (out : ℕ) (msk : ℕ) (tmp : ℕ),
    ⌜args = [m,L.o,L.g,(1+Nat.clog 2 (2*N))*T.card,classBudget N,Nat.clog 2 d,2^Nat.clog 2 d,i,
        src,dst,flow,ta,tb,ea,eb,up,out,msk,tmp] ∧
      flow+ScaledExchange.count m L.o L.g < 2^w ∧ tmp+ScaledExchange.space m L.o L.g < 2^w⌝ *
    Assn.list src (Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeTail) *
    Assn.list dst (Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeHead) *
    Assn.list flow (Euler.table L.indexed.arcs (RoutingNetwork.close F f)) *
    L.exchangeData ta tb ea eb up out * Assn.list msk (bits T).toList *
    Assn.free tmp (ScaledExchange.space m L.o L.g)
  post _ args z := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (ta : ℕ) (tb : ℕ) (ea : ℕ) (eb : ℕ)
      (up : ℕ) (out : ℕ) (msk : ℕ) (tmp : ℕ),
    ⌜args = [m,L.o,L.g,(1+Nat.clog 2 (2*N))*T.card,classBudget N,Nat.clog 2 d,2^Nat.clog 2 d,i,
        src,dst,flow,ta,tb,ea,eb,up,out,msk,tmp] ∧ z=0⌝ *
    Assn.list src (Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeTail) *
    Assn.list dst (Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeHead) *
    Assn.list flow ys * L.exchangeData ta tb ea eb up out * Assn.list msk (bits S).toList *
    Assn.free tmp (ScaledExchange.space m L.o L.g)

theorem closed_eq :
    ScaledExchange.closed f (fun e => decide (e ∈ F)) = RoutingNetwork.close F f := by
  funext a
  cases a <;> simp [ScaledExchange.closed,RoutingNetwork.close]

theorem exchangeSpec_eq :
    L.exchangeSpec F f d i.val w (L.indexed.advance F f hd i) (L.afterLoads F f hd i) =
      ScaledExchange.spec (Equiv.refl _) L.listed.outputs L.matchesRows.gates f
        (fun e => decide (e ∈ F)) ((1+Nat.clog 2 (2*N))*T.card)
        (ExchangeMask.encode (Equiv.refl _) T) (L.shape.layout (branchId m)) hd i w := by
  simp only [exchangeSpec,ScaledExchange.spec,RoutingNetwork.close,ScaledExchange.closed,
    decide_eq_true_eq,L.exchangeData_eq,mask_bits,
    ExchangeMask.support_encode]
  rfl

theorem load_lt (hN : N < 2^w) (hd' : d < 2^w)
    (hr : (L.shape.gates.network d N).Routes F f) (a : L.scene.Arc) : f a < 2^w := by
  refine (hr.1 a).trans_lt ?_
  change L.shape.gates.capacity d N a < 2^w
  cases a with
  | inl e => exact hd'
  | inr b =>
    change (if (L.shape.gates.target b).isSome then N else 0) < 2^w
    split <;> omega

theorem scaled_meets {p : Program} {k : ℕ} (hp : p.HasAt k (ScaledExchange.block k))
    (hw : 2 < 2^w) (hN : N < 2^w) (hd' : d < 2^w)
    (hr : (L.shape.gates.network d N).Routes F f) :
    Meets w p k ((L.exchangeSpec F f d i.val w (L.indexed.advance F f hd i)
      (L.afterLoads F f hd i)).withCost fun _ _ =>
      ScaledExchange.time m L.o L.g (Nat.clog 2 d)) := by
  rw [L.exchangeSpec_eq]
  exact (ScaledExchange.step_valid (Equiv.refl _) L.listed.outputs L.matchesRows.gates f
    (fun e => decide (e ∈ F)) _ _ (L.shape.layout (branchId m)) hd i hp hw
    (L.load_lt F f hN hd' hr) (ExchangeMask.support_encode _ T) (by simp)
    L.tree.tree hr L.shape.gate_bound).1

end GraphicMI.Ram.CentroidRoots.Side
