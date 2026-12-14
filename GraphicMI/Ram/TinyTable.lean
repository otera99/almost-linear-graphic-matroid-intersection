module

public import GraphicMI.Ram.TinyCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

/-! A deterministic decision tree over bounded-width Word RAM inputs. -/

@[expose] public section
namespace GraphicMI.Ram.Tiny
open WordRAM

variable {γ B : ℕ} {p : Program} {ω : ℕ → Bool} (F : List ℕ → List ℕ)

def lookup : List (List ℕ) → Stmt
  | [] => .ret (.const 0)
  | xs::tail => .cond (test xs) (write 0 (F xs)) (lookup tail)

def cost : List (List ℕ) → ℕ
  | [] => 2
  | xs::tail => (test xs).size + 4*(F xs).length + 3 + cost tail

theorem deterministic (domain : List (List ℕ)) : (lookup F domain).NoRand := by
  induction domain with
  | nil => trivial
  | cons xs tail ih => exact ⟨write_noRand _ _,ih⟩

def before (γ : ℕ) (xs ys : List ℕ) := decide (wordSize γ xs ≤ wordSize γ ys)

theorem lookup_runs (hγ : 1 ≤ γ) {xs : List ℕ} (hy : fits (wordSize γ xs) (F xs))
    {domain : List (List ℕ)} (h : domain.Pairwise (fun a b => before γ a b))
    (hx : xs ∈ domain) :
    ∃ z t, Runs (wordSize γ xs) p ω (lookup F domain) (start xs)
      (.returned (F xs).length) z t ∧ ListAt z.mem 0 (F xs) ∧ t ≤ cost F domain := by
  have hw : 1 < 2^wordSize γ xs := by
    have h0 : 1 ≤ wordSize γ xs := Nat.mul_pos hγ (Nat.succ_pos _)
    exact Nat.one_lt_two_pow (by omega)
  induction domain with
  | nil => simp at hx
  | cons a tail ih =>
    obtain ⟨hle,hpair⟩ := List.pairwise_cons.mp h
    by_cases hne : xs = a
    · subst xs
      have ht := test_eval a hw (input_fits hγ a)
      rw [ite_eq_left rfl] at ht
      obtain ⟨z,hz,hs,_⟩ := write_runs (i := 0) (start a) (ω := ω) (p := p)
        (by simpa using hy.1) hy.2
      rw [zero_add] at hz
      refine ⟨z,_,runs_cond_iff.mpr ⟨1,_,ht,hz,rfl⟩,hs,?_⟩
      · rw [cost]; omega
    · have hmem := (List.mem_cons.mp hx).resolve_left hne
      have hlt : wordSize γ a ≤ wordSize γ xs := of_decide_eq_true (hle xs hmem)
      have ht := test_eval xs hw ((input_fits hγ a).mono hlt)
      rw [ite_eq_right hne] at ht
      obtain ⟨z,t,hz,hs,hc⟩ := ih hpair hmem
      refine ⟨z,_,runs_cond_iff.mpr ⟨0,t,ht,hz,rfl⟩,hs,?_⟩
      rw [cost]; omega

noncomputable def keys (γ B : ℕ) : List (List ℕ) :=
  let enc := Σ l : Fin (2^B), (Fin l.val → Fin (2^B))
  let raw := (Finset.univ : Finset enc).toList.map fun u => List.ofFn fun i => (u.2 i).val
  raw.mergeSort (before γ)

theorem keys_ordered (γ B : ℕ) : (keys γ B).Pairwise (fun a b => before γ a b) := by
  apply List.pairwise_mergeSort
  · simp only [before,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  intro a b
  simpa [before] using le_total (wordSize γ a) (wordSize γ b)

theorem keys_mem {xs : List ℕ} (h : fits B xs) : xs ∈ keys γ B := by
  rw [keys,List.mem_mergeSort,List.mem_map]
  refine ⟨⟨⟨_,h.1⟩,fun i => ⟨xs[i.val],h.2 _ (List.getElem_mem i.isLt)⟩⟩,by simp,?_⟩
  exact List.ext_getElem (by simp) fun i hi hj => by simp

noncomputable def table (γ B : ℕ) : Program := ⟨[lookup F (keys γ B)]⟩

theorem table_det (γ B : ℕ) : (table F γ B).IsDeterministic := by
  intro s hs
  simp only [table,List.mem_singleton] at hs
  exact hs.symm ▸ deterministic F _

theorem table_runs (hγ : 1 ≤ γ) {xs : List ℕ} (hw : wordSize γ xs ≤ B)
    (hy : fits (wordSize γ xs) (F xs)) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize γ xs) (table F γ B) xs ω (F xs) t ∧ t ≤ cost F (keys γ B)+2 := by
  obtain ⟨z,t,hz,hs,ht⟩ := lookup_runs F (p := table F γ B) (ω := ω) hγ hy
    (keys_ordered _ _) (keys_mem ((input_fits hγ xs).mono hw))
  exact ⟨_,runsTo_of_entry rfl (input_fits hγ xs).1 hz rfl hs,Nat.add_le_add_right ht 2⟩

end GraphicMI.Ram.Tiny
