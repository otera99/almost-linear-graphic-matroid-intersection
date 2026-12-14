module

public import GraphicMI.ScaledHalving

/-!
# Traversing the odd arcs for Lemma 23

The incidence lists contain two darts for every odd arc, including a loop.
We walk along unused arcs, recording their orientation on first use. An
exhausted adjacency list can end the walk only at its starting point:
the signed divergence is then even by conservation, whereas an open walk
has divergence -1 at its endpoint. The resulting closed trails need not be
spliced into a single Euler tour.

The functional arrays below specify single-index reads and writes. We count
traversal steps, leaving the implementation of indexed storage separate.
-/

@[expose] public section

namespace GraphicMI.MaxFlow.Euler

variable {V A : Type*} (tail head : A → V) (g : A → ℕ)

/-- The Boolean is false when travelling in the original direction. -/
def src (d : A × Bool) : V := if d.2 then head d.1 else tail d.1

def dst (d : A × Bool) : V := if d.2 then tail d.1 else head d.1

structure State (V A : Type*) where
  starts : List V
  cursor : Option V
  adj : V → List (A × Bool)
  mark : A → Option Bool

variable [DecidableEq V]

def push (adj : V → List (A × Bool)) (d : A × Bool) : V → List (A × Bool) :=
  let v := src tail head d
  Function.update adj v (d :: adj v)

/-- One scan of the arcs prepares the incident darts. -/
def incidence : List A → V → List (A × Bool)
  | [] => fun _ => []
  | a :: as =>
    let adj := incidence as
    if g a % 2 = 1 then push tail head (push tail head adj (a, false)) (a, true)
    else adj

def init (vs : List V) (as : List A) : State V A :=
  ⟨vs, none, incidence tail head g as, fun _ => none⟩

variable [DecidableEq A]

/-- Each iteration retires one vertex or consumes one dart, even if the
opposite dart of its arc has already been traversed. -/
def step (s : State V A) : State V A :=
  match s.starts with
  | [] => s
  | start :: rest =>
    let v := s.cursor.getD start
    match s.adj v with
    | [] => ⟨rest, none, s.adj, s.mark⟩
    | d :: ds =>
      let adj := Function.update s.adj v ds
      match s.mark d.1 with
      | some _ => ⟨s.starts, s.cursor, adj, s.mark⟩
      | none => ⟨s.starts, some (dst tail head d), adj, Function.update s.mark d.1 (some d.2)⟩

def walk : ℕ → State V A → State V A
  | 0, s => s
  | n + 1, s => walk n (step tail head s)

/-- With enumerations without repetitions this is exactly |V| + 2|A|
traversal iterations, irrespective of the input flow magnitudes. -/
def orient (vs : List V) (as : List A) : A → Option Bool :=
  (walk tail head (vs.length + 2 * as.length) (init tail head g vs as)).mark

def rounded (mark : A → Option Bool) (a : A) : ℕ :=
  if mark a = some false then g a / 2 + g a % 2 else g a / 2

def signed (mark : A → Option Bool) (a : A) : ℤ :=
  match mark a with
  | none => 0
  | some false => g a % 2
  | some true => -(↑(g a % 2 : ℕ) : ℤ)

variable [Fintype A]

def divergence (mark : A → Option Bool) (v : V) : ℤ :=
  ∑ a, ((if tail a = v then signed g mark a else 0) -
    (if head a = v then signed g mark a else 0))

def wanted (starts : List V) (cur : Option V) (v : V) : ℤ :=
  match starts with
  | [] => 0
  | s :: _ => (if s = v then 1 else 0) - (if cur.getD s = v then 1 else 0)

omit [DecidableEq A] [Fintype A] in
private theorem wanted_none (vs : List V) (v : V) : wanted vs none v = 0 := by
  cases vs with
  | nil => rfl
  | cons s rest => exact sub_self (if s = v then 1 else 0 : ℤ)

structure Valid (s : State V A) : Prop where
  incident : ∀ v d, d ∈ s.adj v → src tail head d = v ∧ g d.1 % 2 = 1
  pending : ∀ d, g d.1 % 2 = 1 → s.mark d.1 = none → d ∈ s.adj (src tail head d)
  retired : ∀ v, v ∉ s.starts → s.adj v = []
  path : ∀ v, divergence tail head g s.mark v = wanted s.starts s.cursor v

omit [DecidableEq A] [Fintype A] in
private theorem mem_push (adj : V → List (A × Bool)) (d e : A × Bool) (v : V) :
    d ∈ push tail head adj e v ↔ (d = e ∧ src tail head d = v) ∨ d ∈ adj v := by
  by_cases h : v = src tail head e
  · subst v
    simp [push]
    grind
  rw [push, Function.update_of_ne h]
  grind

omit [DecidableEq A] [Fintype A] in
private theorem mem_incidence (as : List A) (v : V) (d : A × Bool) :
    d ∈ incidence tail head g as v ↔
      d.1 ∈ as ∧ src tail head d = v ∧ g d.1 % 2 = 1 := by
  induction as with
  | nil => simp [incidence]
  | cons a as ih =>
    rw [incidence]
    split
    · rw [mem_push, mem_push, ih]
      rcases d with ⟨b, _ | _⟩ <;> simp only [Prod.mk.injEq, List.mem_cons] <;> grind
    · rw [ih, List.mem_cons]
      grind

omit [DecidableEq A] in
theorem init_valid (vs : List V) (as : List A) (hv : ∀ v, v ∈ vs) (ha : ∀ a, a ∈ as) :
    Valid tail head g (init tail head g vs as) where
  incident v d hd := ((mem_incidence tail head g as v d).mp hd).2
  pending d ho _ := (mem_incidence tail head g as _ d).mpr ⟨ha _, rfl, ho⟩
  retired v he := (he (hv v)).elim
  path v := by simp [init, divergence, signed, wanted_none]

omit [DecidableEq A] in
/-- At an exhausted vertex, all incident odd arcs have been oriented. -/
private theorem exhausted {s : State V A} (hs : Valid tail head g s)
    {v : V} (he : s.adj v = []) :
    divergence tail head g s.mark v =
      2 * balance tail head (rounded g s.mark) v - balance tail head g v := by
  unfold divergence balance
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hj (b : Bool) (ho : g a % 2 = 1) (hn : s.mark a = none) :
      src tail head (a, b) ≠ v := by
    have h := hs.pending (a, b) ho hn
    intro e
    rw [e, he] at h
    exact List.not_mem_nil h
  have h₁ : g a % 2 = 1 → s.mark a = none → tail a ≠ v := hj false
  have h₂ : g a % 2 = 1 → s.mark a = none → head a ≠ v := hj true
  rcases h : s.mark a with _ | (_ | _)
  · by_cases ho : g a % 2 = 1
    · simp [h₁ ho h, h₂ ho h]
    simp only [signed, rounded, h, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega
  · simp only [signed, rounded, h, ↓reduceIte]
    split_ifs <;> omega
  · simp only [signed, rounded, h, Option.some.injEq, Bool.true_eq_false, ↓reduceIte]
    split_ifs <;> omega

private theorem divergence_update (m : A → Option Bool) (d : A × Bool)
    (hm : m d.1 = none) (ho : g d.1 % 2 = 1) (x : V) :
    divergence tail head g (Function.update m d.1 (some d.2)) x - divergence tail head g m x =
      (if src tail head d = x then 1 else 0) - (if dst tail head d = x then 1 else 0) := by
  unfold divergence
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single d.1]
  · rcases d with ⟨a, _ | _⟩ <;> simp only at hm ho <;>
      simp [signed, src, dst, hm, ho] <;> split_ifs <;> omega
  · intro b _ hba
    simp [signed, Function.update_of_ne hba]
  · simp

omit [DecidableEq A] in
private theorem pop {s : State V A} (hs : Valid tail head g s)
    {v : V} {d : A × Bool} {ds : List (A × Bool)} (he : s.adj v = d :: ds)
    {m : A → Option Bool} {c : Option V}
    (hm : ∀ a, m a = none → s.mark a = none ∧ a ≠ d.1)
    (hp : ∀ x, divergence tail head g m x = wanted s.starts c x) :
    Valid tail head g ⟨s.starts, c, Function.update s.adj v ds, m⟩ where
  incident x e h := by
    apply hs.incident
    by_cases hx : x = v
    · subst x
      rw [he]
      exact List.mem_cons_of_mem _ (by simpa using h)
    simpa [Function.update_of_ne hx] using h
  pending e ho hn := by
    obtain ⟨hold, hne⟩ := hm _ hn
    have hh := hs.pending e ho hold
    change e ∈ Function.update s.adj v ds (src tail head e)
    by_cases hx : src tail head e = v
    · rw [hx, Function.update_self]
      rw [hx, he, List.mem_cons] at hh
      exact hh.resolve_left (fun eq => hne (congrArg Prod.fst eq))
    rw [Function.update_of_ne hx]
    exact hh
  retired x hn := by
    have hx := hs.retired x hn
    have hne : x ≠ v := by rintro rfl; simp [hx] at he
    exact (Function.update_of_ne hne _ _).trans hx
  path := hp

theorem step_valid (hg : ∀ v, balance tail head g v = 0)
    {s : State V A} (hs : Valid tail head g s) : Valid tail head g (step tail head s) := by
  unfold step
  cases hstart : s.starts with
  | nil => exact hs
  | cons t rest =>
    let v := s.cursor.getD t
    dsimp only
    cases he : s.adj (s.cursor.getD t) with
    | nil =>
      have hend : t = v := by
        by_contra hn
        have h := exhausted tail head g hs he
        change divergence tail head g s.mark v = _ at h
        rw [hs.path, hstart, wanted, ite_eq_right hn, ite_eq_left rfl, hg] at h
        omega
      refine ⟨hs.incident, hs.pending, ?_, ?_⟩
      · intro x hx
        by_cases eq : x = t
        · subst x
          rw [hend]
          exact he
        exact hs.retired x (by rw [hstart, List.mem_cons]; exact not_or.mpr ⟨eq, hx⟩)
      · intro x
        change divergence tail head g s.mark x = wanted rest none x
        rw [hs.path, hstart, wanted_none, wanted, show s.cursor.getD t = t from hend.symm, sub_self]
    | cons d ds =>
      dsimp only
      rw [← hstart]
      cases hm : s.mark d.1 with
      | some b =>
        refine pop tail head g hs he ?_ hs.path
        intro a ha
        exact ⟨ha, by intro eq; rw [eq, hm] at ha; contradiction⟩
      | none =>
        apply pop tail head g hs he
        · intro a ha
          by_cases eq : a = d.1
          · simp [eq] at ha
          rw [Function.update_of_ne eq] at ha
          exact ⟨ha, eq⟩
        · intro x
          obtain ⟨hd, ho⟩ := hs.incident v d (by rw [show s.adj v = _ from he]; simp)
          have h := divergence_update tail head g s.mark d hm ho x
          rw [hs.path, hstart, wanted, hd] at h
          rw [hstart, wanted]
          change _ = (if t = x then 1 else 0) - (if dst tail head d = x then 1 else 0)
          unfold v at h
          omega

section Length
variable [Fintype V]

def mass (adj : V → List (A × Bool)) : ℕ := ∑ v, (adj v).length

def remaining (s : State V A) : ℕ := s.starts.length + mass s.adj

omit [Fintype A] [DecidableEq A] in
private theorem mass_update (adj : V → List (A × Bool)) (v : V) (ds : List (A × Bool)) :
    mass (Function.update adj v ds) + (adj v).length = mass adj + ds.length := by
  unfold mass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun w => (adj w).length) (Finset.mem_univ v)]
  have hs : ∑ w ∈ Finset.univ.erase v, (Function.update adj v ds w).length =
      ∑ w ∈ Finset.univ.erase v, (adj w).length := by
    exact Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]
  rw [Function.update_self, hs]
  omega

omit [Fintype A] [DecidableEq A] in
private theorem mass_push (adj : V → List (A × Bool)) (d : A × Bool) :
    mass (push tail head adj d) = mass adj + 1 := by
  unfold push
  dsimp only
  have h := mass_update adj (src tail head d) (d :: adj (src tail head d))
  rw [List.length_cons] at h
  omega

omit [Fintype A] [DecidableEq A] in
theorem init_bound (vs : List V) (as : List A) :
    remaining (init tail head g vs as) ≤ vs.length + 2 * as.length := by
  change vs.length + mass (incidence tail head g as) ≤ _
  apply Nat.add_le_add_left
  induction as with
  | nil => simp [mass, incidence]
  | cons a as ih =>
    rw [incidence, List.length_cons]
    split
    · rw [mass_push, mass_push]
      omega
    · omega

omit [Fintype A] in
theorem step_count (s : State V A) (h : s.starts ≠ []) :
    remaining (step tail head s) + 1 = remaining s := by
  unfold step remaining
  cases hs : s.starts with
  | nil => exact (h hs).elim
  | cons t rest =>
    dsimp only
    cases he : s.adj (s.cursor.getD t) with
    | nil => dsimp only; rw [List.length_cons]; omega
    | cons d ds =>
      have hc := mass_update s.adj (s.cursor.getD t) ds
      rw [he, List.length_cons] at hc
      dsimp only
      cases s.mark d.1 <;> dsimp only <;> omega

theorem finish (hg : ∀ v, balance tail head g v = 0) (n : ℕ)
    (s : State V A) (hs : Valid tail head g s) (hn : remaining s ≤ n) :
    Valid tail head g (walk tail head n s) ∧ (walk tail head n s).starts = [] := by
  induction n generalizing s with
  | zero =>
    unfold remaining at hn
    exact ⟨hs, List.length_eq_zero_iff.mp (by omega : s.starts.length = 0)⟩
  | succ n ih =>
    rw [walk]
    apply ih _ (step_valid tail head g hg hs)
    by_cases h : s.starts = []
    · have empty (v : V) : s.adj v = [] := hs.retired v (by simp [h])
      simp [step, h, remaining, mass, empty]
    · have := step_count tail head s h
      omega

theorem orient_spec (hg : ∀ v, balance tail head g v = 0)
    (vs : List V) (as : List A) (hv : ∀ v, v ∈ vs) (ha : ∀ a, a ∈ as) :
    (∀ a, g a % 2 = 1 → orient tail head g vs as a ≠ none) ∧
    (∀ v, divergence tail head g (orient tail head g vs as) v = 0) ∧
    (∀ v, balance tail head (rounded g (orient tail head g vs as)) v = 0) := by
  obtain ⟨hfin, hemp⟩ := finish tail head g hg _ _
    (init_valid tail head g vs as hv ha) (init_bound tail head g vs as)
  let s := walk tail head (vs.length + 2 * as.length) (init tail head g vs as)
  have empty (v : V) : s.adj v = [] := hfin.retired v (by simp [hemp])
  have closed (v : V) : divergence tail head g s.mark v = 0 := by
    unfold s
    rw [hfin.path, hemp, wanted]
  refine ⟨?_, closed, ?_⟩
  · intro a ho hn
    have h : (a, false) ∈ s.adj _ := hfin.pending (a, false) ho hn
    rw [empty] at h
    exact List.not_mem_nil h
  · intro v
    change balance tail head (rounded g s.mark) v = 0
    have h := exhausted tail head g (s := s) hfin (empty v)
    rw [hg, closed] at h
    omega

end Length

end GraphicMI.MaxFlow.Euler
