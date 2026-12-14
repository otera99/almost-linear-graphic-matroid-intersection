module

public import GraphicMI.Ram.PriceWord
public import GraphicMI.Ram.FlowTables

/-!
# Decoding the transshipment returned by a priced flow call

Both runs use the same arc order and the same optimum, including ties.
The table driver and distance decoder have separate input layouts.
The time bound on the decoder uses the local-size term in the call charge.
-/

@[expose] public section

namespace GraphicMI.Ram
open WordRAM MinCostFlow FlowDriver

universe u

variable {D d N t : ℕ}

private theorem log_bound {n : ℕ} (hn : n ≤ (N+2)^(D+1))
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    Nat.log 2 n + 1 ≤ (bits N)^2 := by
  have hl := (Nat.log_mono_right (b := 2) (hn.trans (below N _))).trans_eq
    (Nat.log_pow (by decide) _)
  have hb : 1 ≤ bits N := Nat.succ_pos _
  have hs : D+2 ≤ widthBound D := by
    apply le_trans _ (Nat.le_mul_of_pos_left (scale D) (by omega : 0 < scale D+4))
    unfold scale
    omega
  rw [pow_two]
  refine le_trans ?_ ((Nat.mul_le_mul_right (bits N) hs).trans
    (hN.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))))
  rw [show D+2 = D+1+1 from rfl,Nat.add_mul,one_mul]
  exact Nat.add_le_add hl hb

variable {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V] {C : PriceProgram.{u}}
  {P : CostNetwork V A} {π : V → ℤ} {U : ℕ} {args : List Expr}

theorem PriceProgram.Receipt.size (h : C.Receipt args D N P π t) :
    Fintype.card (Option V) ≤ (N+2)^(D+1) ∧
    Fintype.card (A ⊕ V) ≤ (N+2)^(D+1) ∧
    (Fintype.card (Option V)+Fintype.card (A ⊕ V)+2) * (bits N)^2 ≤ t := by
  obtain ⟨_,_,_,hh⟩ := h
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have hr : reserve P.priceInput N ≤ t := (Nat.le_add_left _ _).trans ht
  have hm := hh.2.1.2.1
  simp only [reserve,localSize,CostNetwork.priceInput,CostNetwork.instanceD_m] at hr hm
  exact ⟨hh.2.1.1,hm,hr⟩

theorem PriceProgram.Receipt.decode_time (h : C.Receipt args D N P π t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    (Fintype.card (Option V)+Fintype.card (A ⊕ V)+1) *
      (Nat.log 2 (Fintype.card (Option V))+1) ≤ t :=
  (Nat.mul_le_mul (Nat.le_succ _) (log_bound h.size.1 hN)).trans h.size.2.2

namespace PriceColumns

def DistanceRun (C : PriceProgram.{u}) (P : CostNetwork V A) (π : V → ℤ)
    (U d D N t : ℕ) : Prop :=
  let ι := Fintype.equivFin (Option V)
  let σ := Fintype.equivFin (A ⊕ V)
  ∃ g, P.augmented.Best (CostNetwork.supply V) g ∧ P.Reads g π ∧
    let ys := P.augmented.arcValues ι σ g
    TableRun C.program C.c D N P.priceInput ys t ∧
    let xs := network P ι σ U ys
    wordSize 2 xs ≤ 2*((d+4)*bits N+1) ∧
    ∀ ω, ∃ s, RunsTo (wordSize 2 xs) Difference.Arcs.prog xs ω
      (List.ofFn (distances ι π)) s ∧ s ≤ 800*t

def PayloadRun {V W E X Y A : Type*} [DecidableEq V] [DecidableEq W] {m n : ℕ}
    (G : LGraph V E) (H : LGraph W E) (f : Fin m ≃ E) (M : RoutingNetwork (G.Live H) X A)
    (ι : Option (X ⊕ Y) ≃ Fin n) (π : X ⊕ Y → ℤ) (B : ℕ) (a : E → ℤ)
    (cert : Certified E) (d N : ℕ) : Prop :=
  let xs := source G H f M ι π B a cert.forest
  wordSize 2 xs ≤ 2*((d+4)*bits N+1) ∧
  ∀ ω, ∃ s, RunsTo (wordSize 2 xs) prog xs ω (SplitCheck.payload f B cert) s ∧ s ≤ 80*m+112

end PriceColumns

open PriceColumns

theorem PriceProgram.Receipt.decode (h : C.Receipt args D N P π t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) (hd : D+1 ≤ d)
    (hp : ∀ v, π v ≤ 0) (hu : ∀ v, (π v).natAbs ≤ U) (hU : U ≤ (N+2)^d)
    (hc : ∀ i, (P.cost i).natAbs ≤ (N+2)^d) : DistanceRun C P π U d D N t := by
  obtain ⟨g,hg,hr,ht⟩ := h.table hN
  obtain ⟨hn,hm,_⟩ := h.size
  have hb := Nat.pow_le_pow_right (by omega : 0 < N+2) hd
  refine ⟨g,hg,hr,ht,network_width P _ _ U g hg.1 (hn.trans hb) (hm.trans hb) hU hc,?_⟩
  intro ω
  obtain ⟨s,hg',ht'⟩ := recover P (Fintype.equivFin _) (Fintype.equivFin _) U g π hp hu
    hg.1 hr ω
  refine ⟨s,hg',ht'.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 800 (h.decode_time hN)

end GraphicMI.Ram
