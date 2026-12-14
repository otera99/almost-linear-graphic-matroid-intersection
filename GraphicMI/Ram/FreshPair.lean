module

public import GraphicMI.Ram.FreshPack

/-!
# Corollary 4 with a fresh tape at each occurrence of a child

The root solver uses both graphs. Its two recursive calls receive the
same labels, but the two endpoint compactions and representative columns
may be different, even when the input graphs happen to coincide.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM LGraph Sampling

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

variable {m n r N k l b d A w : ℕ} {κ μ : Type*}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : CentroidRoots.Source G N) (Y : CentroidRoots.Source H N)
    (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N)

def initial : Local G N where
  m := m
  n := n
  graph := G
  ix := Function.Embedding.refl _
  vertex := Function.Embedding.refl _
  present := ⟨fun _ => rfl,fun _ => rfl⟩
  edges := Finset.univ
  image := by simp
  source := X
  size := hn

noncomputable def restricted (I : Finset (Fin m)) (R : CentroidRoots.Source (Child.graph G I) N) :
    Local G N where
  m := I.card
  n := Child.vertices G I
  graph := Child.graph G I
  ix := Restrict.index I
  vertex := (Child.local_presentation G I).choose
  present := (Child.local_presentation G I).choose_spec
  edges := I
  image := Restrict.index_image I
  source := R
  size := by
    have h : I.card ≤ m := I.card_le_univ.trans_eq (by simp)
    simpa [Fintype.card_sum] using (Nat.add_le_add h h).trans (by simpa [Fintype.card_sum] using hn : m+m ≤ N)

variable (p : Program) (c : ℕ) (F : Choose κ G N b A) (J : Choose μ H N b A)
    (ctx : κ) (ctx' : μ)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N) (a : Fin m → ℤ)

def pairTicket (m : ℕ) (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N) : Query N :=
  ⟨.pair m,k,l,hk,hl,uk,ul⟩

noncomputable def pair : Tree (Tape (N := N) b A) (Option (G.DoublePacking H k l)) :=
  .ask (pairTicket m hk hl uk ul) fun τ =>
    let I := ScaledPlan.run (X.pairPlan Y p c hk hl) a b A τ
    let L := F ctx (initial X hn) (pairTicket m hk hl uk ul) τ false I
    let R := J ctx' (initial Y hn) (pairTicket m hk hl uk ul) τ true I
    fork (descend p c F (Nat.clog 2 N) L.1 (restricted hn I L.2) k)
      (descend p c J (Nat.clog 2 N) R.1 (restricted hn I R.2) l)
      (DoublePacking.combine I)

def pairBudget (m N k l : ℕ) := (m+1)+(Nat.clog 2 N*m+(k-1)+(Nat.clog 2 N*m+(l-1)))

theorem pair_bound :
    Bound size (pair X Y hn p c F J ctx ctx' hk hl uk ul a) (pairBudget m N k l) := by
  refine Bound.ask (i := pairTicket m hk hl uk ul) fun τ => ?_
  let I := ScaledPlan.run (X.pairPlan Y p c hk hl) a b A τ
  apply Bound.mono (Bound.fork (descend_bound _ _ _ _ _ _ _) (descend_bound _ _ _ _ _ _ _))
  have h : I.card ≤ m := I.card_le_univ.trans_eq (by simp)
  have := Nat.mul_le_mul_left (Nat.clog 2 N) h
  exact Nat.add_le_add (Nat.add_le_add_right this _) (Nat.add_le_add_right this _)

theorem pair_all :
    All (fun x => ∀ y, x = some y → DoublePacking.Optimal a y)
      (pair X Y hn p c F J ctx ctx' hk hl uk ul a) := by
  intro τ
  apply All.fork
  intro L R y hy
  refine ⟨y.left.packing,y.right.packing,?_⟩
  rw [DoublePacking.labels_eq _ hy]
  exact ScaledPlan.dominates (X.pairPlan Y p c hk hl) a X.size τ

theorem pair_failure (b : ℕ) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Risk (N^b) 1 (fun τ : Tape b A (pairTicket m hk hl uk ul) =>
      let I := ScaledPlan.run (X.pairPlan Y p c hk hl) a b A τ
      ¬ (G.Packing k I ∧ H.Packing l I)) := by
  classical
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  let P := X.pairPlan Y p c hk hl
  let W := ScaledPlan.run P a b A
  change Risk (N^b) 1 (fun τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A =>
    ¬ (G.Packing k (W τ) ∧ H.Packing l (W τ)))
  apply Risk.iff_count.mpr
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (ScaledPlan.rejections (X.pairPlan Y p c hk hl) a X.size
    (by omega) ha b)
  congr 2
  apply Finset.filter_congr
  intro τ _
  unfold ScaledPlan.attempt
  split
  next h => exact iff_of_false (not_not_intro h) (by simp)
  next h => exact iff_of_true h rfl

theorem pair_bad (P : Adaptive.Source (Tape (N := N) b A)) (hA : 1 ≤ A)
    (ha : ∀ e, a e ≤ (A : ℤ)) :
    Bad P (N^b) (1+(k-1+(l-1))) (pair X Y hn p c F J ctx ctx' hk hl uk ul a) (· = none) := by
  have hp := hk.trans_le uk
  refine Fresh.ask (pair_failure X Y p c hk hl uk ul a b ha) ?_
  intro τ good
  have hg := not_not.mp good
  refine Bad.fork
    (descend_bad p c F _ _ P hp hA hk uk (uk.trans (Nat.le_pow_clog (by decide) N)) hg.1)
    (descend_bad p c J _ _ P hp hA hl ul (ul.trans (Nat.le_pow_clog (by decide) N)) hg.2) ?_
  exact fun L R hL hR hnone => ((DoublePacking.combine_none _ L R).mp hnone).elim hL hR

theorem pair_estimate (F : Choose κ G N (b+1) A) (J : Choose μ H N (b+1) A)
    (s : Settings N (b+1) d w) (hkl : k+l ≤ N) (hA : 1 ≤ A)
    (ha : ∀ e, a e ≤ (A : ℤ)) (hb : 0 < b) :
    let t := pair X Y hn p c F J ctx ctx' hk hl uk ul a
    let P := s.sampler A
    let C := sampling P (s.bill A) t
    Estimate (attempt P t) (DoublePacking.Optimal a) C
      ((rounds N (b+1) A+2)*pairBudget m N k l) (N^b) :=
  Fresh.estimate _ _ (pair_all _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (pair_bad X Y hn p c F J ctx ctx' hk hl uk ul a (s.sampler A) hA ha)
    (by omega) s.big hb (s.work (pair_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _))

end GraphicMI.Ram.Fresh
