module

public import GraphicMI.Ram.DeliverCode

/-! One verified program through child initialization for both scaled problems. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Reduction FlowDriver LGraph

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

variable {p Q : Program} {n r m N c D k l b d j A f w J W e : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N) (hp : p.HasAt f (code Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (h : Allowance Q c D N b d (j+1) δ) (slack : Slack N j δ)
    (hA : A ≤ N^d) (a : Fin m → ℤ) (ha : ∀ i, (a i).natAbs ≤ A)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)

include hp hlo hhi h slack hA ha hk' hl'

theorem children_pair
    (L : Limits N m n r D e J W w (scaledRounds N b A))
    (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) (z : ℕ × ℕ) (id : Fin m → ℕ) :
    let u := perturb a N τ.1
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl u
    let state := P.state τ.2
    let s := state (scaledRounds N b A-1)
    let F := X.stage s.1.property
    let M := Y.stage s.2.property
    let Z := F.pair M
    let xs := values Z.order (Z.net k l u) Q c D N
    let I := ScaledPlan.run (X.pairPlan Y (prog Q c) (scale D+4) hk hl) a b A τ
    Budgeted p w f m N j δ (deliverPairSpec X Y (negCosts u z) k l
      (TrialDraw.values τ.2) (2*l*classBudget N) (fun i => (state i).1.val)
      (fun i => (state i).2.val)
      id I F.g M.g xs w e J (scaledRounds N b A-1)) := by
  intro u P state s F M Z xs I
  obtain ⟨hgo,hchild,hloop⟩ := code_parts hp
  obtain ⟨t,ht,hb⟩ := scaled_pair X Y hloop hlo hhi h hA a ha hk hl hk' hl' L τ z
  have hw : 18 < 2^w := by
    have := L.long
    have hc : Ram.bits N ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hlo
    exact lt_trans (by omega : 18 < w) Nat.lt_two_pow_self
  have hx := Child.pair_final X Y hchild hw Q c D hk hl id a τ
  have he : F.o = (selected G m).card := rank_eq X s.1.property
  have he' : M.o = (selected H m).card := rank_eq Y s.2.property
  have hch : Meets w p (f+1) ((Child.pairSpec G H I id xs
      (selected G m).card F.g (selected H m).card M.g w).withCost
      fun _ _ => Child.bothTime m I.card I.card) := by
    change Meets w p (f+1) ((Child.pairSpec G H I id xs
      F.o F.g M.o M.g w).withCost fun _ _ => _) at hx
    rw [he,he'] at hx
    exact hx
  refine ⟨_,deliver_pair X Y _ k l _ _ _ _ id I hgo ht hch,?_⟩
  exact slack.add L.edges I I hb

theorem children_split (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (L : Limits N m n n D e J W w (scaledRounds N b A))
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) (z z₂ : ℕ × ℕ) (id : Fin m → ℕ) :
    let u := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hsize u
    let state := P.state τ.2
    let s := state (scaledRounds N b A-1)
    let F := X.stage s.1.property
    let M := X.stage s.2.property
    let Z := F.split (s := s) M
    let xs := values Z.order (Z.net k l u) Q c D N
    let I := X.splitRun (prog Q c) (scale D+4) hk hl hsize a b A τ
    Budgeted p w f m N j δ (deliverSplitSpec X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l
      (TrialDraw.values τ.2) (2*l*classBudget N) (fun i => (state i).1.val)
      (fun i => (state i).2.val)
      id I.toLeft I.toRight F.g M.g xs w e J (scaledRounds N b A-1)) := by
  intro u P state s F M Z xs I
  obtain ⟨hgo,hchild,hloop⟩ := code_parts hp
  obtain ⟨t,ht,hb⟩ := scaled_split X hloop hlo hhi h hA a ha hk hl hk' hl' hsize L τ z z₂
  have hw : 18 < 2^w := by
    have := L.long
    have hc : Ram.bits N ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hlo
    exact lt_trans (by omega : 18 < w) Nat.lt_two_pow_self
  have hx := Child.split_final X hchild hw Q c D hk hl id hsize a τ
  have he : F.o = (selected G m).card := rank_eq X s.1.property
  have he' : M.o = (selected G m).card := rank_eq X s.2.property
  have hch : Meets w p (f+1) ((Child.splitSpec G I.toLeft I.toRight id xs
      (selected G m).card F.g (selected G m).card M.g w).withCost
      fun _ _ => Child.bothTime m I.toLeft.card I.toRight.card) := by
    change Meets w p (f+1) ((Child.splitSpec G I.toLeft I.toRight id xs
      F.o F.g M.o M.g w).withCost fun _ _ => _) at hx
    rw [he,he'] at hx
    exact hx
  refine ⟨_,deliver_split X _ _ k l _ _ _ _ id I.toLeft I.toRight hgo ht hch,?_⟩
  exact slack.add L.edges I.toLeft I.toRight hb

end GraphicMI.Ram.ForestRound
