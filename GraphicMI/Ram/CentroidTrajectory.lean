module

public import GraphicMI.Ram.CentroidPlans

/-!
# Scan counts and solver times on the same three trajectories

The initial forest is always the union-find output. All bounds count
every visited state, regardless of the final feasibility check.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Source

open LGraph WordRAM

set_option synthInstance.maxSize 8192

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {A b k l j d D c : ℕ} {p : Program} {δ : ℝ}
  (X : Source G N) (Y : Source H N)

def charge (T : Finset (Fin m)) := totalScans G (table n X.roots) (bits T) N

theorem charge_le {T : Finset (Fin m)} (ht : G.SpanningForest T) :
    X.charge T ≤ 152 * (1 + Nat.clog 2 (2*N)) * (m+1) := X.scans_le ht

def scanLimit (N m t : ℕ) := t * (304 * (1 + Nat.clog 2 (2*N)) * (m+1))

theorem scans_two {t : ℕ} (T U : Fin t → Finset (Fin m))
    (hs : ∀ i, G.SpanningForest (T i) ∧ H.SpanningForest (U i)) :
    (∑ i, (X.charge (T i) + Y.charge (U i))) ≤ scanLimit N m t := by
  have he : 304 * (1 + Nat.clog 2 (2*N)) * (m+1) =
      152 * (1 + Nat.clog 2 (2*N)) * (m+1) + 152 * (1 + Nat.clog 2 (2*N)) * (m+1) := by
    rw [show 304 = 152 + 152 by rfl,Nat.add_mul,Nat.add_mul]
  unfold scanLimit
  rw [he]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Nat.add_le_add (X.charge_le (hs i).1) (Y.charge_le (hs i).2))

variable (h : Budget.{0,0} p c D N b d j δ) (hA : A ≤ N ^ d)
  (a : Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)

include h hA ha

theorem ordinary_calls (τ : AlgorithmTape (Fin m) N b A) :
    let w := perturb a N τ.1
    let step := Policy.step (PairTables.policy p c (X.ordinary Y)) w
    let start := (selected G m,selected H m)
    PairTables.Calls p c (X.ordinary Y) D j δ start.1 start.2 a τ ∧
      (∑ i : Fin (trialRounds N b A),
        (X.charge (trialLeft step start i.val τ.2) + Y.charge (trialRight step start i.val τ.2))) ≤
        scanLimit N m (trialRounds N b A) := by
  refine ⟨PairTables.calls _ _ _ h X.size (selected_spanning G) (selected_spanning H) hA a ha τ,?_⟩
  exact X.scans_two Y _ _ fun i =>
    (Policy.spec (PairTables.policy p c (X.ordinary Y)) X.size _).invariant
      (init := (selected G m,selected H m)) ⟨selected_spanning G,selected_spanning H⟩ i.val τ.2

variable (hk : 0 < k) (hl : 0 < l) (hu : k ≤ N) (hv : l ≤ N)
include hu hv

theorem pair_calls (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) :
    let w := perturb a N τ.1
    let P := X.pairPlan Y p c hk hl w
    let S := fun i : Fin (scaledRounds N b A) => P.state τ.2 i.val
    (Transcript N m (scaledRounds N b A) j δ fun i t =>
      let Z := X.paired Y w (S i)
      Z.order.Delivered (Z.tables.net k l w) p c D N t) ∧
    (∑ i, (X.charge (S i).1.val + Y.charge (S i).2.val)) ≤ scanLimit N m (scaledRounds N b A) := by
  let w := perturb a N τ.1
  let P := X.pairPlan Y p c hk hl w
  let S := fun i : Fin (scaledRounds N b A) => P.state τ.2 i.val
  refine ⟨transcript ?_,X.scans_two Y _ _ (fun i => ⟨(S i).1.property,(S i).2.property⟩)⟩
  intro i
  let Z := X.paired Y w (S i)
  have hf := pair_conforms Z.L.toScene Z.R.toScene Z.order h.1 X.size hu hv hA a ha τ.1
  have ht := h.2 A hA _ (le_max_right _ _) Z.order (Z.tables.net k l w) _ hf
  exact ⟨(Z.order.dispatch (Z.tables.net k l w) p c N).time,ht.1,by simpa only [Fintype.card_fin] using ht.2⟩

theorem split_calls (hN : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let w := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan p c hk hl hN w
    let S := fun i : Fin (scaledRounds N b A) => P.state τ.2 i.val
    (Transcript N m (scaledRounds N b A) j δ fun i t =>
      let Z := X.split w (S i)
      Z.order.Delivered (Z.net k l w) p c D N t) ∧
    (∑ i, (X.charge (S i).1.val + X.charge (S i).2.val)) ≤ scanLimit N m (scaledRounds N b A) := by
  let w := perturb (Sum.elim a a) N τ.1
  let P := X.splitPlan p c hk hl hN w
  let S := fun i : Fin (scaledRounds N b A) => P.state τ.2 i.val
  refine ⟨transcript ?_,X.scans_two X _ _ (fun i => ⟨(S i).1.property,(S i).2.property⟩)⟩
  intro i
  let Z := X.split w (S i)
  have hf := split_conforms Z.L.toScene Z.R.toScene Z.order h.1 X.size hu hv hA (Sum.elim a a)
    (by rintro (e | e) <;> exact ha e) τ.1
  have ht := h.2 A hA _ (le_max_right _ _) Z.order (Z.net k l w) _ hf
  exact ⟨(Z.order.dispatch (Z.net k l w) p c N).time,ht.1,by simpa only [Fintype.card_fin] using ht.2⟩

end GraphicMI.Ram.CentroidRoots.Source
