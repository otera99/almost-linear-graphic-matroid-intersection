module

public import GraphicMI.Ram.PriceReadout
public import GraphicMI.Ram.HostedPrice
public import GraphicMI.Ram.PotentialSize

/-!
# Producing the price certificate of the same successful trial

The three runs are for the table driver, the weighted union-find
distance decoder, and the signed price writer. The layout adapters and
the selected-edge bitmap are provided by the caller.
-/

@[expose] public section

namespace GraphicMI
open WordRAM Ram Ram.FlowDriver Ram.PriceColumns

universe u v e

variable {D d N t : ℕ} {args : List Expr}

theorem Ram.PriceProgram.Receipt.residual_bounds
    {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]
    {C : PriceProgram.{u}} {P : CostNetwork V A} {π : V → ℤ} {U : ℕ} {g : A → ℕ}
    (h : C.Receipt args D N (P.residual g) π t)
    (hg : P.Minimizes g) (hc : ∑ i, (P.cost i).natAbs ≤ U) :
    (∀ v, π v ≤ 0 ∧ (π v).natAbs ≤ U) ∧ (∀ i, ((P.residual g).cost i).natAbs ≤ U) := by
  have hp (v : V) : π v ≤ 0 ∧ (π v).natAbs ≤ U := by
    obtain ⟨f,hf,hr,_⟩ := h
    rw [(P.residual g).reads_unique hf.1 hr
      ((P.residual g).reads_sourcePrices (P.residual_nonneg g hg) hf)]
    exact ⟨(P.residual_bound hg v).1, (P.residual_bound hg v).2.trans hc⟩
  refine ⟨hp,?_⟩
  have ha (i : A) : (P.cost i).natAbs ≤ U :=
    (Finset.single_le_sum (f := fun i => (P.cost i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hc
  rintro (i|i)
  · exact ha i
  · simpa only [CostNetwork.residual,Sum.elim_inr,Int.natAbs_neg] using ha i

theorem Ram.PriceProgram.Receipt.residual_decode
    {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]
    {C : PriceProgram.{u}} {P : CostNetwork V A} {π : V → ℤ} {U : ℕ} {g : A → ℕ}
    (h : C.Receipt args D N (P.residual g) π t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) (hd : D+1 ≤ d)
    (hg : P.Minimizes g) (hc : ∑ i, (P.cost i).natAbs ≤ U) (hu : U ≤ (N+2)^d) :
    DistanceRun C (P.residual g) π U d D N t ∧ (∀ v, π v ≤ 0 ∧ (π v).natAbs ≤ U) := by
  obtain ⟨hp,ha⟩ := h.residual_bounds hg hc
  exact ⟨h.decode hN hd (fun v => (hp v).1) (fun v => (hp v).2) hu
    (fun i => (ha i).trans hu),hp⟩

namespace FlowImplementation

theorem price_mass {X Y A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (L : RoutingNetwork E X A) (R : RoutingNetwork E Y B) {u : E → ℤ} {M : ℕ}
    (hn : Fintype.card E ≤ N) (ha : ∀ i, (u i).natAbs ≤ M) :
    (∑ i, ((Coupling.network L R (N+1) u).cost i).natAbs) ≤ N*M := by
  simp only [show (∑ i, ((Coupling.network L R (N+1) u).cost i).natAbs) =
    ∑ i, (u i).natAbs by simp [Coupling.network,Fintype.sum_sum_type]]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hn

variable {F : FlowImplementation.{u,v,e}} {C : PriceProgram.{max u v e}}
  {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {b A m B : ℕ}
  {hn : Fintype.card E ≤ N} {a : E → ℤ} {τ : AlgorithmTape E N b A} {cert : Certified E}

theorem PriceReceipt.readout (h : F.PriceReceipt C G H hn a τ args D t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N)
    (f : Fin m ≃ E) (ha : ∀ i, (a i).natAbs ≤ B) (hb : B ≤ (N+2)^d)
    (hout : F.certified G H hn a b A τ = some cert) :
    let L := G.restrict (G.embed H)
    let R := H.restrict (G.embed H)
    let u := G.liveProfit H a
    let P := F.plans G H hn (perturb u N (fun i => τ.1 i.val))
    let state := trialState (P.step (classBudget_pos N)) (L.start,R.start) τ.2
      (trialRounds N b A - 1)
    ∃ (hx : L.SpanningForest state.1) (hy : R.SpanningForest state.2),
      let M := (P.left _ hx).net
      let Q := (P.right _ hy).net
      let g := P.flow _ _ hx hy
      let S := (Coupling.network M Q (N+1) u).residual g
      let r := max D d + 1
      ∃ π, DistanceRun C S π (N*B) r D N t ∧
        PayloadRun G H f M (Fintype.equivFin _) π B a cert r N := by
  intro L R u P state
  obtain ⟨hx,hy,π,hc,he⟩ := h
  refine ⟨hx,hy,?_⟩
  intro M Q g S r
  have hn' := (G.live_card H).trans hn
  have hopt := Coupling.restore_min M Q u g hn' hn' (fun i : G.Live H => τ.1 i.val)
    (P.optimal _ _ hx hy)
  have hsum := price_mass M Q (u := u) hn' (fun i => ha i.val)
  have hD : D+1 ≤ r := Nat.succ_le_succ (le_max_left _ _)
  have hd := Nat.pow_le_pow_right (show 0 < N+2 by omega) (show d+1 ≤ r from
    Nat.succ_le_succ (le_max_right _ _))
  have hu : N*B ≤ (N+2)^r := by
    apply le_trans _ hd
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) hb
  obtain ⟨hrun,hp⟩ := hc.residual_decode hN hD hopt hsum hu
  refine ⟨π,hrun,?_⟩
  have hw := Nat.pow_le_pow_right (show 0 < N+2 by omega) hD
  have hm : m ≤ (N+2)^r := by
    have he' : m = Fintype.card E := by simpa using Fintype.card_congr f
    have hb' : N+2 ≤ (N+2)^r := Nat.le_pow (show 0 < r by omega)
    omega
  have hB : B ≤ (N+2)^r := hb.trans
    (Nat.pow_le_pow_right (by omega) (by unfold r; omega))
  obtain ⟨I,_,rfl⟩ := Option.map_eq_some_iff.mp hout
  rw [he]
  exact ⟨source_width G H f M _ π B a I (hc.size.1.trans hw) hm hB ha
    (fun v => (hp v).2.trans hu),extract G H f M _ π B a (fun v => (hp v).1) ha I⟩

end FlowImplementation
end GraphicMI
