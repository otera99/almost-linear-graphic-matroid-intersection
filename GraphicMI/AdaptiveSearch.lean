module

public import GraphicMI.AdaptiveTransfer
public import GraphicMI.SearchSlots

/-!
# Adaptive binary search retaining the two endpoint answers

Initial endpoints are queried only if retained until the end. Each interior
query is made at most once. Any failed interior query ends the attempt.
On termination the two saved endpoint reports are passed directly to
the finalizer. The reports may include certificates from the root flow.
-/

@[expose] public section

namespace GraphicMI.Adaptive

universe u v z y
variable {ι : Type u} {T : ι → Type v} {β : Type z}

namespace Tree

variable {κ : Type*} {U : κ → Type*}

/-- Embed the queries of a subtree into a larger product of tables. -/
def embed (f : ι → κ) (get : ∀ i, U (f i) → T i) : Tree T β → Tree U β
  | .ret x => .ret x
  | .ask i next => .ask (f i) fun x => embed f get (next (get i x))

theorem embed_eval (f : ι → κ) (get : ∀ i, U (f i) → T i) (t : Tree T β) (τ : Table U) :
    (t.embed f get).eval τ = t.eval (fun i => get i (τ (f i))) := by
  induction t with
  | ret => rfl
  | ask i next ih => exact ih _

theorem embed_weight (f : ι → κ) (get : ∀ i, U (f i) → T i) (t : Tree T β)
    (w : κ → ℕ) (τ : Table U) :
    (t.embed f get).weight w τ = t.weight (fun i => w (f i)) (fun i => get i (τ (f i))) := by
  induction t with
  | ret => rfl
  | ask i next ih => rw [embed,weight_ask,weight_ask,ih]

end Tree

namespace Search

variable {Y : ℕ → Type y} (ask : (k : ℕ) → Tree T (Option (Y k)))
  (test : (k : ℕ) → Option (Y k) → Bool)
  (finish : (l r : ℕ) → Option (Y l) → Option (Y r) → Option β)

def report (l r : ℕ) (a : Tree T (Option (Y l))) (b : Tree T (Option (Y r))) :=
  a.bind fun x => b.bind fun y => Tree.ret (finish l r x y)

def descend : ℕ → (l r : ℕ) → Tree T (Option (Y l)) → Tree T (Option (Y r)) → Tree T (Option β)
  | 0, l, r, a, b => report finish l r a b
  | n+1, l, r, a, b =>
      if l+1 < r then
        let k := (l+r)/2
        (ask k).bind fun x =>
          if x.isSome then
            if test k x then descend n l k a (.ret x) else descend n k r (.ret x) b
          else .ret none
      else report finish l r a b

def run (m : ℕ) : Tree T (Option β) :=
  descend ask test finish (Nat.clog 2 m) 0 m (ask 0) (ask m)

variable (τ : Table T)

def answer (k : ℕ) := (ask k).eval τ
def passes (k : ℕ) := test k (answer ask τ k)
def ready (q : BudgetSearch.Result) := ∀ k ∈ q.queries, answer ask τ k ≠ none

open Classical in
theorem descend_eval (n l r : ℕ) (a : Tree T (Option (Y l))) (b : Tree T (Option (Y r)))
    (ha : a.eval τ = answer ask τ l) (hb : b.eval τ = answer ask τ r) :
    let q := BudgetSearch.search (passes ask test τ) n l r
    (descend ask test finish n l r a b).eval τ =
      if ready ask τ q then finish q.lo q.hi (answer ask τ q.lo) (answer ask τ q.hi)
        else none := by
  induction n generalizing l r with
  | zero => simp [descend,report,Tree.eval_bind,Tree.eval,BudgetSearch.search,ready,ha,hb]
  | succ n ih =>
    rw [descend,BudgetSearch.search]
    split
    next h =>
      rw [Tree.eval_bind]
      dsimp only
      generalize (l+r)/2 = k
      rw [← show answer ask τ k = (ask k).eval τ from rfl]
      by_cases hx : answer ask τ k ≠ none
      · rw [ite_eq_left (Option.isSome_iff_ne_none.mpr hx)]
        by_cases ht : passes ask test τ k = true
        · rw [ite_eq_left (show test k (answer ask τ k) = true from ht), ite_eq_left ht]
          rw [ih l k a (.ret (answer ask τ k)) ha rfl]; simp [ready,hx]; congr 1
        · rw [ite_eq_right (show ¬test k (answer ask τ k) = true from ht), ite_eq_right ht]
          rw [ih k r (.ret (answer ask τ k)) b rfl hb]; simp [ready,hx]; congr 1
      · rw [ite_eq_right (mt Option.isSome_iff_ne_none.mp hx)]
        simp [Tree.eval,ready,show answer ask τ k = none from not_ne_iff.mp hx]
    next => simp [report,Tree.eval_bind,Tree.eval,ready,ha,hb]

open Classical in
theorem run_eval (m : ℕ) :
    let q := BudgetSearch.run (passes ask test τ) m
    (run ask test finish m).eval τ =
      if ready ask τ q then finish q.lo q.hi (answer ask τ q.lo) (answer ask τ q.hi)
        else none := by
  exact descend_eval ask test finish τ _ _ _ _ _ rfl rfl

variable (w : ι → ℕ)

/-- Charge each observed interior call and each final endpoint at most once.
An endpoint which already has an answer costs zero to retrieve. -/
theorem descend_charge (n l r : ℕ) (a : Tree T (Option (Y l))) (b : Tree T (Option (Y r)))
    (ha : a.weight w τ ≤ (ask l).weight w τ) (hb : b.weight w τ ≤ (ask r).weight w τ) :
    let q := BudgetSearch.search (passes ask test τ) n l r
    (descend ask test finish n l r a b).weight w τ ≤
      ((q.queries ++ [q.lo,q.hi]).map (fun k => (ask k).weight w τ)).sum := by
  induction n generalizing l r with
  | zero =>
    simp only [descend,report,Tree.weight_bind,Tree.weight_ret,Nat.add_zero,BudgetSearch.search,
      List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    exact Nat.add_le_add ha hb
  | succ n ih =>
    rw [descend,BudgetSearch.search]
    split
    next =>
      rw [Tree.weight_bind]
      dsimp only
      generalize (l+r)/2 = k
      simp only [List.cons_append,List.map_cons,List.sum_cons]
      apply Nat.add_le_add_left
      split
      · by_cases ht : passes ask test τ k = true
        · rw [ite_eq_left (show test k ((ask k).eval τ) = true from ht),ite_eq_left ht]
          exact ih l k _ _ ha (Nat.zero_le _)
        · rw [ite_eq_right (show ¬test k ((ask k).eval τ) = true from ht),ite_eq_right ht]
          exact ih k r _ _ (Nat.zero_le _) hb
      · exact Nat.zero_le _
    next =>
      simp only [report,Tree.weight_bind,Tree.weight_ret,Nat.add_zero,List.nil_append,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      exact Nat.add_le_add ha hb

theorem run_charge (m : ℕ) :
    let q := BudgetSearch.run (passes ask test τ) m
    (run ask test finish m).weight w τ ≤
      ((q.hi :: (q.hi-1) :: q.queries).map (fun k => (ask k).weight w τ)).sum := by
  have hq : (BudgetSearch.run (passes ask test τ) m).lo =
      (BudgetSearch.run (passes ask test τ) m).hi - 1 := by
    by_cases hm : 0 < m
    · have hs := BudgetSearch.run_spec (passes ask test τ) (L := fun _ => True)
        (R := fun _ => True) trivial trivial hm (fun _ _ _ => by simp)
      rw [hs.adjacent,Nat.add_sub_cancel]
    · simp [BudgetSearch.run,BudgetSearch.search,Nat.eq_zero_of_not_pos hm]
  refine (descend_charge ask test finish τ w (Nat.clog 2 m) 0 m (ask 0) (ask m) le_rfl le_rfl).trans ?_
  simp only [BudgetSearch.run] at hq ⊢
  simp only [hq,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil]
  omega

theorem run_weight (B : ℕ) (hw : ∀ k, (ask k).weight w τ ≤ B) (m : ℕ) :
    (run ask test finish m).weight w τ ≤ (Nat.clog 2 m + 2) * B := by
  have hlen := (BudgetSearch.slots (passes ask test τ) (Nat.clog 2 m) 0 m).length
  refine (run_charge ask test finish τ w m).trans ?_
  have bound (xs : List ℕ) : (xs.map (fun k => (ask k).weight w τ)).sum ≤ xs.length * B := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm _ B]
      exact Nat.add_le_add (hw _) ih
  exact (bound _).trans (Nat.mul_le_mul_right B (Nat.add_le_add_right hlen 2))

end Search
end GraphicMI.Adaptive
