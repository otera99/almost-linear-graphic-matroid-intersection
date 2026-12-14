module

public import GraphicMI.Ram.CentroidOracle
public import GraphicMI.SplitCharge
import Mathlib.Tactic.Ring

/-!
# Charges on a recursive trace of the compact oracle

Each request runs the initial source program once. Both sides use its
initial forest and share the component IDs. Their later masks may differ.
The labels on the weighted and unit-profit requests are indexed by the
chosen local orders, with all repeated and empty requests included.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph WordRAM

variable {V E : Type*} {G : LGraph V E} {N d r b A m D c j : ℕ}
  {name : V → ℕ} {order : ∀ S : Finset E, Fin S.card ≃ ↥S}
  {p : Program} {δ : ℝ}

def Boot.rate (N : ℕ) := 1974 * Nat.clog 2 (2*N) + 4394

theorem Boot.bound_le (hm : m ≤ N) : Boot.bound m ≤ Boot.rate N * (m+1) := by
  have hc := Nat.clog_mono_right 2 (show m+m ≤ 2*N by omega)
  have hl := (Nat.log_le_clog 2 (2*m)).trans (Nat.clog_mono_right _ (Nat.mul_le_mul_left 2 hm))
  unfold Boot.bound Boot.rate Compact.bound
  calc
    _ ≤ 1884*m * Nat.clog 2 (2*N) + 4018*m + 1104 +
        90*m * Nat.clog 2 (2*N) + 376*m + 250 := by gcongr
    _ ≤ _ := by nlinarith

abbrev Task (E : Type*) (N b A : ℕ) := Query E (RandomLayer E N b A) N

namespace Family

set_option synthInstance.maxSize 8192

variable (F : Family G N d name order)

def setup (q : Task E N b A) := (F q.edges).time

def sample (order : ∀ S : Finset E, Fin S.card ≃ ↥S) (q : Task E N b A) :=
  reindex (order q.edges) (q.sample (index q.edges q.lower q.upper))

def profits (order : ∀ S : Finset E, Fin S.card ≃ ↥S) (q : Task E N b A) :=
  let a := q.a ∘ labels (order q.edges)
  perturb (Sum.elim a a) N (sample order q).1

noncomputable def current (p : Program) (c : ℕ) (q : Task E N b A) (i : Fin (scaledRounds N b A)) :=
  have hl := q.lower
  let P := (F q.edges).source.splitPlan p c (by omega : 0 < q.k/2)
    (by omega : 0 < q.k-q.k/2) (F q.edges).size (profits order q)
  P.state (sample order q).2 i.val

noncomputable def visits (p : Program) (c : ℕ) (q : Task E N b A) :=
  let X := (F q.edges).source
  ∑ i, (X.charge (F.current p c q i).1.val + X.charge (F.current p c q i).2.val)

def delivered (p : Program) (c D : ℕ) (q : Task E N b A) (i : Fin (scaledRounds N b A)) (t : ℕ) :=
  let w := profits order q
  let Z := (F q.edges).source.split w (F.current p c q i)
  Z.order.Delivered (Z.net (q.k/2) (q.k-q.k/2) w) p c D N t

def visitRate (N b A : ℕ) := scaledRounds N b A * (304 * (1 + Nat.clog 2 (2*N)))

theorem visits_le (p : Program) (c : ℕ) (q : Task E N b A) :
    F.visits p c q ≤ visitRate N b A * q.size := by
  let X := (F q.edges).source
  let S := F.current p c q
  have h := X.scans_two X (fun i => (S i).1.val) (fun i => (S i).2.val)
    (fun i => ⟨(S i).1.property,(S i).2.property⟩)
  rw [Source.scanLimit, ← Nat.mul_assoc] at h
  exact h

theorem setup_le (q : Task E N b A) : F.setup q ≤ Boot.rate N * q.size := by
  have hn := (F q.edges).source.size
  rw [Fintype.card_fin] at hn
  exact (F q.edges).limit.trans (Boot.bound_le hn)

theorem request_calls (h : Budget.{0,0} p c D N b r j δ) (hA : A ≤ N^r)
    (q : Task E N b A) (ha : ∀ e, (q.a e).natAbs ≤ A) :
    Transcript N q.edges.card (scaledRounds N b A) j δ (F.delivered p c D q) := by
  have hlo := q.lower
  have hhi := q.upper
  exact ((F q.edges).source.split_calls h hA (q.a ∘ labels (order q.edges)) (fun _ => ha _)
    (by omega : 0 < q.k/2) (by omega : 0 < q.k-q.k/2) (by omega) (by omega)
    (F q.edges).size (sample order q)).1

theorem charge (qs : List (Task E N b A)) (work : Task E N b A → ℕ) (R : ℕ)
    (h : ∀ q, work q ≤ R * q.size) : (qs.map work).sum ≤ R * (qs.map Query.size).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h q) ih

variable [Fintype E] [DecidableEq E]

theorem trace_work (p : Program) (c : ℕ) (hN : 0 < N)
    (n : ℕ) (S : Finset E) (k : ℕ) (a : E → ℤ) (τ : Fin n → RandomLayer E N b A) :
    let qs := (F.oracle p c hN b A).trace n S k a τ
    (qs.map F.setup).sum ≤ Boot.rate N * (n*S.card + (k-1)) ∧
    (qs.map (F.visits p c)).sum ≤ visitRate N b A * (n*S.card + (k-1)) := by
  have hv := (F.oracle p c hN b A).trace_size n S k a τ
  exact ⟨(charge _ _ _ F.setup_le).trans (Nat.mul_le_mul_left _ hv),
    (charge _ _ _ (F.visits_le p c)).trans (Nat.mul_le_mul_left _ hv)⟩

def Billed (p : Program) (c D : ℕ) (δ : ℝ) (qs : List (Task E N b A)) :=
  ∃ t : Task E N b A → Fin (scaledRounds N b A) → ℕ,
    (qs.map fun q => ∑ i, (t q i : ℝ)).sum ≤ ((N : ℝ) + 2) ^ (1 + δ) ∧
    ∀ q ∈ qs, ∀ i, F.delivered p c D q i (t q i)

theorem trace_calls (h : Budget.{0,0} p c D N b r 2 δ) (hA : A ≤ N^r) (hone : 1 ≤ A)
    (S : Finset E) (k : ℕ) (hk : k ≤ N) (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)
    {n : ℕ} (hd : (n : ℝ) + 1 ≤ Real.log ((N : ℝ) + 2) ^ 2)
    (τ : Fin n → RandomLayer E N b A) :
    F.Billed p c D δ ((F.oracle p c (lt_of_lt_of_le (by decide : 0 < 2) h.1) b A).trace n S k a τ) := by
  let Q := F.oracle p c (lt_of_lt_of_le (by decide : 0 < 2) h.1) b A
  let qs := Q.trace n S k a τ
  have each (q : Task E N b A) (hq : q ∈ qs) :
      ∃ t : Fin (scaledRounds N b A) → ℕ,
        Real.log ((N : ℝ) + 2) ^ 2 * (∑ i, (t i : ℝ)) ≤ q.size * ((N : ℝ) + 2) ^ δ ∧
          ∀ i, F.delivered p c D q i (t i) := by
    have hp := Q.trace_profits (S := S) (k := k) hone ha τ q hq
    obtain ⟨t,ht,hb⟩ := F.request_calls h hA q hp
    exact ⟨t,by simpa only [Query.size,Nat.cast_add,Nat.cast_one] using hb,ht⟩
  choose! t ht he using each
  refine ⟨t,?_,he⟩
  have hcard : S.card ≤ N := by simpa using (F S).source.size
  have hs := (Q.trace_size n S k a τ).trans
    (Nat.add_le_add (Nat.mul_le_mul_left n hcard) le_rfl)
  exact charge_total (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    hd hs hk (charge_list qs Query.size (fun q => ∑ i, (t q i : ℝ)) _ _ ht)

end Family
end GraphicMI.Ram.CentroidRoots
