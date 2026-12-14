module

public import GraphicMI.FlowPrice

/-! Return the optimal forest and both prices on the very same trial. -/

@[expose] public section
namespace GraphicMI

theorem Restart.Guarantee.attach {Ω X Y : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] {f : Ω → Option X} {P : X → Prop}
    {Q : Y → Prop} {M : ℕ} (h : Guarantee f P M) (hM : 2 ≤ M) (g : Ω → X → Y)
    (hg : ∀ τ x, f τ = some x → P x → Q (g τ x)) :
    Guarantee (fun τ => (f τ).map (g τ)) Q M := by
  apply guarantee _ _ hM
  · intro ω y hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact hg ω x hx (h.correct (fun _ => ω) 1 x hx)
  · have hc := h.counts 1
    rw [failed_prefixes, Fintype.card_fun, Fintype.card_fin, pow_one, pow_one, pow_one] at hc
    have he : (Finset.univ.filter fun τ => (f τ).map (g τ) = none) =
        (Finset.univ.filter fun τ => f τ = none) := by
      ext τ
      simp
    rwa [he]

structure Certified (E : Type*) where
  forest : Finset E
  left : E → ℤ
  right : E → ℤ

variable {V W E : Type*} (G : LGraph V E) (H : LGraph W E)

def Certified.Valid (a : E → ℤ) (C : Certified E) : Prop :=
  G.CommonOptimum H a C.forest ∧ PriceSplit G.Forest H.Forest a C.forest C.left C.right

variable [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {N b A : ℕ} (hn : Fintype.card E ≤ N) (a : E → ℤ)

namespace LGraph

noncomputable def certified (b A : ℕ) (τ : AlgorithmTape E N b A) : Option (Certified E) :=
  (G.intersection H hn a b A τ).map fun I =>
    ⟨I,G.intersectionPrice H hn a τ,fun e => a e - G.intersectionPrice H hn a τ e⟩

theorem certified_guarantee (hN : 2 ≤ N) (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.certified H hn a b A) (Certified.Valid G H a) (N ^ b) := by
  unfold certified
  refine (G.intersection_guarantee H hn hN hb hA).attach (hN.trans (Nat.le_pow hb)) _ ?_
  exact fun τ _ hx ho => ⟨ho,G.intersection_price H hn a τ hx⟩

end LGraph

namespace FlowImplementation

noncomputable def certified (F : FlowImplementation) (b A : ℕ)
    (τ : AlgorithmTape E N b A) : Option (Certified E) :=
  (F.attempt G H hn a b A τ).map fun I =>
    ⟨I,F.price G H hn a τ,fun e => a e - F.price G H hn a τ e⟩

theorem certified_guarantee (F : FlowImplementation) (hN : 2 ≤ N)
    (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (F.certified G H hn a b A) (Certified.Valid G H a) (N ^ b) := by
  unfold certified
  refine (F.guarantee G H hn hN hb hA).attach (hN.trans (Nat.le_pow hb)) _ ?_
  exact fun τ _ hx ho => ⟨ho,F.price_spec G H hn a τ hx⟩

end FlowImplementation
end GraphicMI
