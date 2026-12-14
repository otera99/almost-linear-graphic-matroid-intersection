module

public import GraphicMI.Ram.CentroidRecords

/-!
# Initializing the three policies with the forest output of the word RAM

The scaled policy template uses a default existential spanning forest.
Here both initial forests are explicitly set to the union-find outputs.
The updates, table orders and the isolation analysis continue to apply.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts WordRAM

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {A b k l : ℕ}

namespace Source

/-- Any faithfully named, loopless local request gives the reusable
component column and the exact first mask. -/
theorem from_compact {V E : Type*} (G : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ)
    (h : Compact.Faithful G f name) (hl : ∀ i, G.src (f i) ≠ G.dst (f i))
    (hn : m ≤ N) (ω : ℕ → Bool) :
    let xs := Compact.input (Compact.values G f name)
    ∃ n ≤ 2*m, ∃ (K : LGraph (Fin n) (Fin m)) (v : Fin n ↪ V) (D : Source K N) (t u : ℕ),
      Presents G K v f ∧ Tight K ∧
      RunsTo (wordSize 2 xs) Compact.prog xs ω (encode K) t ∧
      RunsTo (wordSize 2 (encode K)) prog (encode K) ω
        ([(selected K m).card,m] ++ srcCells K ++ dstCells K ++
          (D.stage (selected_spanning K)).flags.toList ++ (table n D.roots).toList) u ∧
      t ≤ Compact.bound m ∧ u ≤ 90*m * Nat.log 2 (2*m) + 376*m + 162 := by
  obtain ⟨n,hc,K,v,S,t,u,hp,ht,hk,hs,_,h₁,h₂,h₃,h₄⟩ := compact_start G f name h hl ω
  rw [output_tables] at h₂
  exact ⟨n,hc,K,v,⟨S,hs,hk,hc,by simpa using hn⟩,t,u,hp,ht,h₁,h₂,h₃,h₄⟩

variable (D : Source G N) (E : Source H N) (p : Program) (c : ℕ)

noncomputable def initial (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) :
    ScaledState G H :=
  (⟨selected G m,selected_spanning G⟩,⟨selected H m,selected_spanning H⟩)

theorem ordinary_guarantee (hn : 2 ≤ N) (hb : 0 < b)
    {a : Fin m → ℤ} (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (Policy.attempt (PairTables.policy p c (D.ordinary E))
      (selected G m) (selected H m) a b A) (G.CommonOptimum H a) (N ^ b) :=
  PairTables.guarantee _ _ _ D.size hn hb (selected_spanning G) (selected_spanning H) ha

variable (hk : 0 < k) (hl : 0 < l)

noncomputable def pairPlan (w : Fin m → ℤ) :
    ScaledPlan (ScaledModel.pair G H k l) (ScaledState G H) w (scaledStep N)
      (scaledAlphabet k l N) :=
  { PairIndexed.plan p c (D.paired E) D.size hk hl w with init := initial G H }

theorem pair_guarantee [NeZero k] [NeZero l] (hn : 2 ≤ N) (hb : 0 < b)
    {a : Fin m → ℤ} (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (ScaledPlan.attempt (D.pairPlan E p c hk hl) a b A)
      (fun I => G.Packing k I ∧ H.Packing l I ∧ ∀ J,
        G.Packing k J ∧ H.Packing l J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e) (N ^ b) := by
  apply Restart.guarantee _ _ (hn.trans (Nat.le_pow hb))
  · intro τ I hi
    obtain ⟨⟨hG,hH⟩,ho⟩ := ScaledPlan.exact _ _ D.size τ hi
    exact ⟨hG,hH,ho⟩
  · exact ScaledPlan.rejections _ _ D.size (by omega) ha b

variable (hN : Fintype.card (Fin m ⊕ Fin m) ≤ N)

noncomputable def splitPlan (w : Fin m ⊕ Fin m → ℤ) :
    ScaledPlan (ScaledModel.split G k l) (ScaledState G G) w (scaledStep N)
      (scaledAlphabet k l N) :=
  { SplitIndexed.plan p c D.split hN hk hl w with init := initial G G }

noncomputable def splitRun (a : Fin m → ℤ) (b A : ℕ)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :=
  ScaledPlan.run (D.splitPlan p c hk hl hN) (Sum.elim a a) b A τ

theorem split_correct (a : Fin m → ℤ)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let Z := D.splitRun p c hk hl hN a b A τ
    Disjoint Z.toLeft Z.toRight ∧
      ∀ I, G.Packing (k+l) I → (∑ e ∈ I, a e) ≤ ∑ e ∈ Z.toLeft ∪ Z.toRight, a e := by
  let P := D.splitPlan p c hk hl hN
  have hd := ScaledPlan.valid P (Sum.elim a a) τ
  refine ⟨hd,?_⟩
  intro I hI
  obtain ⟨J,hJ,rfl⟩ := ScaledSplit.packing_iff_legal.mp hI
  have hu := ScaledPlan.dominates P (Sum.elim a a) hN τ J hJ
  rw [ScaledSplit.profit a hJ.1,ScaledSplit.profit a hd] at hu
  exact hu

open Classical in
theorem split_failures (hn : 0 < N) (a : Fin m → ℤ) (ha : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (Finset.univ.filter fun τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A =>
      ¬ ScaledSplit.Legal G k l (D.splitRun p c hk hl hN a b A τ)).card * N ^ b ≤
      Fintype.card (ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  have hp := ScaledPlan.rejections (D.splitPlan p c hk hl hN) (Sum.elim a a) hN hn
    (A := A) (by rintro (e | e) <;> exact ha e) b
  refine le_trans (le_of_eq ?_) hp
  congr 2
  apply Finset.filter_congr
  intro τ _
  unfold ScaledPlan.attempt
  split
  · rename_i h
    exact iff_of_false (not_not_intro h) (by simp)
  · rename_i h
    exact iff_of_true h rfl

end Source

end GraphicMI.Ram.CentroidRoots
