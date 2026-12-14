module

public import GraphicMI.Ram.ScaledSide

/-!
# The same machine step implements the ordinary policy

A class in [0,K) has zero quotient by K. At multiplicity one the dyadic
selector has no bits and the load array remains the original circulation.
Consequently the ordinary update is obtained on the original trial tape.
-/

@[expose] public section
namespace GraphicMI.Ram.ScaledExchange

open Gates Gates.Layout

variable {V E O D R : Type*} {G : LGraph V E} {N : Gates E O D} {m o g K : ℕ}
  (idx : E ≃ Fin m) (od : O ≃ Fin o) (gd : D ≃ Fin g) {H : N.Realization G}
  (f : Arc E O D → ℕ) (active : E → Bool) (bound : ℕ) (u : Vector Bool m)
  [DecidableEq E] {T : Finset E} (L : Layout R H T K) (j : Fin K)

def ordinaryIndex (j : Fin K) : Fin (2*1*K) :=
  ⟨j.val,by have := j.isLt; omega⟩

omit [DecidableEq E] in
theorem unit_sample (N : Gates E O D) (a : Fin (2^Nat.clog 2 1)) :
    sample idx od gd f active N a = closed f active := by
  change MaxFlow.Euler.Indexed.get (arcId idx od gd)
    (Vector.ofFn (fun j => closed f active ((arcId idx od gd).symm j))) = _
  exact MaxFlow.Euler.Indexed.get_tabulate _ _

theorem zero_pass :
    sampled idx od gd f active (by decide : 0 < 1) (ordinaryIndex j) N = closed f active ∧
    result idx od gd f active bound u L (by decide) (ordinaryIndex j) =
      L.maskUpdate idx u active bound f j := by
  have hq : (ordinaryIndex j).val / K = 0 := Nat.div_eq_of_lt j.isLt
  obtain ⟨a,ha,_⟩ := take_sample (by decide : 0 < 1) (ordinaryIndex j)
    (by rw [hq]; exact Nat.two_pow_pos _)
  have hcls : (updateIndex 1 K (by decide) (ordinaryIndex j)).2 = j := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  obtain ⟨hs,hu⟩ := selected idx od gd f active bound u L (by decide) (ordinaryIndex j) ha
  have hb : bits (closed f active) = active := by
    funext e
    cases he : active e <;> simp [bits,closed,he]
  rw [hs,hu,unit_sample,hcls,hb]
  exact ⟨rfl,rfl⟩

end GraphicMI.Ram.ScaledExchange

namespace GraphicMI.Ram.CentroidRoots.Side

open WordRAM WordRAM.Sep LGraph TreeCuts ScaledExchange

set_option synthInstance.maxSize 8192

variable {n m N w : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (L : Side G T N) (F : Finset (Fin m)) (f : L.scene.Arc → ℕ)
  (j : Fin (classBudget N))

theorem ordinary_eq (hr : (L.shape.gates.network 1 N).Routes F f) :
    L.indexed.advance F f (by decide : 0 < 1) (ordinaryIndex j) =
      exchanged T (exchangeClass F (L.scene.tag f) j) (L.scene.out f) ∧
    L.afterLoads F f (by decide : 0 < 1) (ordinaryIndex j) =
      Euler.table L.indexed.arcs (RoutingNetwork.close F f) := by
  let e := Equiv.refl (Fin m)
  let b := (1+Nat.clog 2 (2*N))*T.card
  let u := ExchangeMask.encode e T
  let M := L.shape.layout (branchId m)
  let act := fun x => decide (x ∈ F)
  obtain ⟨hs,hu⟩ := zero_pass e L.listed.outputs L.matchesRows.gates f act b u M j
  constructor
  · change ExchangeMask.support e
      (result e L.listed.outputs L.matchesRows.gates f act b u M (by decide) (ordinaryIndex j)).1 = _
    rw [hu]
    exact (M.maskUpdate_spec (ExchangeMask.support_encode e T) (active := act)
      (by simp [act]) hr L.shape.gate_bound j).1
  · unfold afterLoads
    unfold e act at hs
    rw [hs]
    exact congrArg (Euler.table L.indexed.arcs) (L.closed_eq F f)

theorem ordinary_meets {p : Program} {k : ℕ} (hp : p.HasAt k (ScaledExchange.block k))
    (hw : 2 < 2^w) (hN : N < 2^w)
    (hr : (L.shape.gates.network 1 N).Routes F f) :
    Meets w p k ((L.exchangeSpec F f 1 j.val w
      (exchanged T (exchangeClass F (L.scene.tag f) j) (L.scene.out f))
      (Euler.table L.indexed.arcs (RoutingNetwork.close F f))).withCost fun _ _ =>
      ScaledExchange.time m L.o L.g 0) := by
  obtain ⟨ht,hy⟩ := L.ordinary_eq F f j hr
  rw [←ht,←hy]
  exact L.scaled_meets F f (by decide) (ordinaryIndex j) hp hw hN (by omega) hr

end GraphicMI.Ram.CentroidRoots.Side
