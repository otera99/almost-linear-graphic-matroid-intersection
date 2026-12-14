module

public import GraphicMI.Ram.PriceEmit

/-!
# A single linked solver invocation producing the certificate payload

The augmented residual instance, arc columns, address map and selected
forest are inputs. The execution includes the solver, flow decoder,
positive-support processing and all signed price calculations.
-/

@[expose] public section

namespace GraphicMI
open WordRAM Ram Ram.FlowDriver Ram.PriceColumns Filter

universe u v e x y

theorem Ram.PriceDriver.prog_det (C : PriceProgram.{u}) :
    (PriceDriver.prog C.program C.c).IsDeterministic := by
  have reloc (r b : ℕ) (s : Stmt) : s.NoRand → (relocStmt r b s).NoRand := by
    induction s <;> simp_all [relocStmt,Stmt.NoRand]
  intro s hs
  simp only [PriceDriver.prog,List.mem_append] at hs
  rcases hs with hs | hs
  · simp only [PriceDriver.front,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      wram_no_rand
  · simp only [runner,List.mem_cons,List.mem_map] at hs
    rcases hs with rfl | ⟨q,hq,rfl⟩
    · cases C.c <;> simp [runnerEntry,computeWordSizeStmt,copyWordsStmt,Stmt.NoRand]
    · exact reloc _ _ _ (C.deterministic q hq)

noncomputable def Ram.PriceDriver.prepared {V W E : Type*} [DecidableEq V] [DecidableEq W]
    {X : Type x} {Y : Type y} {A : Type (max x y)} {L : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X] [DecidableEq Y] {m : ℕ}
    (G : LGraph V E) (H : LGraph W E) (f : Fin m ≃ E)
    (M : RoutingNetwork (G.Live H) X L) (S : CostNetwork (X ⊕ Y) A)
    (N B : ℕ) (a : E → ℤ) (I : Finset E) :=
  let ι := Fintype.equivFin (Option (X ⊕ Y))
  PriceDriver.data N S (N*B) B (SplitCheck.codes f B a) (address G H f M ι)
    (I.map f.symm.toEmbedding) (sink G H M ι)

namespace FlowImplementation

variable {F : FlowImplementation.{u,v,e}} {C : PriceProgram.{max u v e}}
  {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {N b A m B D d t : ℕ}
  {hn : Fintype.card E ≤ N} {a : E → ℤ} {τ : AlgorithmTape E N b A} {cert : Certified E}
  {args : List Expr}

def Generates (F : FlowImplementation.{u,v,e}) (C : PriceProgram.{max u v e})
    (G : LGraph V E) (H : LGraph W E) (f : Fin m ≃ E) (hn : Fintype.card E ≤ N)
    (a : E → ℤ) (τ : AlgorithmTape E N b A) (cert : Certified E) (B r t : ℕ) : Prop :=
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
    let xs := PriceDriver.prepared G H f M S N B a cert.forest
    let w := wordSize (scale r+4) xs
    w ≤ widthBound r * bits N ∧ ∀ ω, ∃ s, RunsTo w (PriceDriver.prog C.program C.c) xs ω
      (SplitCheck.payload f B cert) s ∧ s ≤ 801*t+80*m+300

theorem PriceReceipt.generate (h : F.PriceReceipt C G H hn a τ args D t)
    (hN : widthBound (max D d) * bits N ≤ bits N / 4000 * bits N)
    (f : Fin m ≃ E) (ha : ∀ i, (a i).natAbs ≤ B) (hb : B ≤ (N+2)^d)
    (hout : F.certified G H hn a b A τ = some cert) :
    F.Generates C G H f hn a τ cert B (max D d) t := by
  unfold Generates
  intro L R u P state
  obtain ⟨hx,hy,π,hc,he⟩ := h
  refine ⟨hx,hy,?_⟩
  intro M Q g S xs w
  have hn' := (G.live_card H).trans hn
  have hopt := Coupling.restore_min M Q u g hn' hn' (fun i : G.Live H => τ.1 i.val)
    (P.optimal _ _ hx hy)
  have hsum := price_mass M Q (u := u) hn' (fun i => ha i.val)
  obtain ⟨hp,hcost⟩ := hc.residual_bounds hopt hsum
  have hm : m ≤ N := by simpa only [← Fintype.card_congr f,Fintype.card_fin] using hn
  have hB := hb.trans (Nat.pow_le_pow_right (by omega : 0 < N+2)
    (show d ≤ max D d+1 by omega))
  have hu : N*B ≤ (N+2)^(max D d+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  obtain ⟨I,_,rfl⟩ := Option.map_eq_some_iff.mp hout
  have hgo := hc.emit hN (le_max_left _ _) hu hB hp hcost (SplitCheck.codes f B a)
    (address G H f M (Fintype.equivFin _)) (I.map f.symm.toEmbedding)
    (sink G H M (Fintype.equivFin _)) hm (SplitCheck.codes_bound f B a ha)
    (address_lt G H f M _)
  have hneg := fun v => (hp v).1
  dsimp only [PriceColumns.result] at hgo
  rw [left_eq G H f M _ π B a hneg ha,right_eq G H f M _ π B a hneg ha] at hgo
  rw [he]
  exact hgo

theorem generates_eventually (F : FlowImplementation.{u,v,e}) (C : PriceProgram.{max u v e})
    (args : List Expr) (b d : ℕ) :
    ∃ r : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
        [DecidableEq V] [DecidableEq W] [DecidableEq E] {m : ℕ}
        (G : LGraph V E) (H : LGraph W E) (f : Fin m ≃ E) (hn : Fintype.card E ≤ N)
        (a : E → ℤ), (∀ i, (a i).natAbs ≤ A) → ∀ τ : AlgorithmTape E N b A,
        ∀ cert, F.certified G H hn a b A τ = some cert →
          ∃ t, F.Generates C G H f hn a τ cert A r t ∧
            (t : ℝ) ≤ ((N : ℝ)+2)^(1+δ) := by
  obtain ⟨D,hD⟩ := F.hosted_prices C args b d
  refine ⟨max D d,fun δ hδ => ?_⟩
  filter_upwards [hD δ hδ,host_limit (widthBound (max D d))] with N h hN
  intro A hA V W E _ _ _ _ _ _ m G H f hn a ha τ cert hout
  obtain ⟨t,hr,ht⟩ := h A hA G H hn a ha τ
  exact ⟨t,hr.generate hN f ha (hA.trans (Nat.pow_le_pow_left (by omega) _)) hout,ht⟩

end FlowImplementation
end GraphicMI
