module

public import GraphicMI.ComponentRank
public import GraphicMI.PreprocessBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A vertex stores the sum of one positive word per incident edge.
Each summand lies in [m+1,2(m+1)), so the quotient by m+1 is exactly
one iff the vertex has degree one. The remainder then identifies the
unique edge. -/

@[expose] public section
namespace GraphicMI.Ram.Peel

variable {m : ℕ} (G : LGraph ℕ (Fin m)) (S : Finset (Fin m)) (x : ℕ)

def edges := S.filter fun e => G.src e = x ∨ G.dst e = x

def value (e : Fin m) := m+1+e.val

def mass := ∑ e ∈ edges G S x, value e

def leaf := mass G S x / (m+1) = 1

theorem edge_mem (e : Fin m) :
    e ∈ edges G S x ↔ e ∈ S ∧ (G.src e = x ∨ G.dst e = x) := Finset.mem_filter

theorem value_lt (e : Fin m) : value e < 2*(m+1) := by unfold value; omega

theorem bound : (edges G S x).card*(m+1) ≤ mass G S x ∧
    mass G S x ≤ m*(2*(m+1)) := by
  have h := (edges G S x).card_le_univ.trans_eq (Fintype.card_fin m)
  constructor
  · simpa [mass] using Finset.sum_le_sum (s := edges G S x)
      (fun e _ => show m+1 ≤ value e from Nat.le_add_right _ _)
  · refine le_trans ?_ (Nat.mul_le_mul_right (2*(m+1)) h)
    simpa [mass] using Finset.sum_le_sum (s := edges G S x) (fun e _ => (value_lt e).le)

theorem leaf_iff : leaf G S x ↔ (edges G S x).card = 1 := by
  constructor
  · intro h
    have hm := (bound G S x).1
    have hlt : mass G S x < 2*(m+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (show mass G S x/(m+1) < 2 by rw [h]; decide)
    by_cases he : (edges G S x).card = 0
    · simp [leaf,mass,Finset.card_eq_zero.mp he] at h
    by_contra hc
    have := Nat.mul_le_mul_right (m+1) (show 2 ≤ (edges G S x).card by omega)
    omega
  · intro h
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
    rw [leaf,mass,he,Finset.sum_singleton]
    have hi : value e/(m+1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (value_lt e)
    have hj : 1 ≤ value e/(m+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr
      (show 1*(m+1) ≤ value e by unfold value; omega)
    omega

theorem incident {e : Fin m} (he : e ∈ S)
    (hx : G.src e = x ∨ G.dst e = x) : 0 < (edges G S x).card :=
  Finset.card_pos.mpr ⟨e,(edge_mem G S x e).mpr ⟨he,hx⟩⟩

theorem forest_leaf (hg : G.Loopless) (hf : G.Forest S) (hs : S.Nonempty) :
    ∃ x, leaf G S x := by
  let U := S.image G.src ∪ S.image G.dst
  have hi (e) (he : e ∈ S) : G.src e ∈ U ∧ G.dst e ∈ U :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
  have hbound := G.forest_card_on U hf hi
  have hsum : ∑ v ∈ U, (edges G S v).card = S.card * 2 := by
    have hsum' (v) : (edges G S v).card =
        ∑ e ∈ S, if G.src e = v ∨ G.dst e = v then 1 else 0 := by simp [edges]
    simp only [hsum']
    rw [Finset.sum_comm]
    suffices ∀ e ∈ S, (∑ v ∈ U, if G.src e = v ∨ G.dst e = v then 1 else 0) = (2:ℕ) by
      simpa using Finset.sum_congr (s₁ := S) rfl this
    intro e he
    rw [Finset.sum_boole,show (U.filter fun v => G.src e = v ∨ G.dst e = v) =
        {G.src e,G.dst e} from ?_]
    · simp [hg e]
    ext v
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨_,h|h⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    rintro (rfl | rfl)
    · exact ⟨(hi e he).1,Or.inl rfl⟩
    · exact ⟨(hi e he).2,Or.inr rfl⟩
  by_contra! h
  have hl (v) (hv : v ∈ U) : 2 ≤ (edges G S v).card := by
    have hn : (edges G S v).card ≠ 1 := fun he => h v ((leaf_iff G S v).mpr he)
    have hp : 0 < (edges G S v).card := by
      rcases Finset.mem_union.mp hv with h' | h'
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h'
        exact incident G S _ he (Or.inl rfl)
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h'
        exact incident G S _ he (Or.inr rfl)
    omega
  have h₁ : U.card*2 ≤ S.card*2 := by simpa [hsum] using Finset.sum_le_sum hl
  have h₂ := Finset.card_pos.mpr hs
  omega

theorem remove {e : Fin m} (hg : G.Loopless) (he : edges G S x = {e}) :
    G.Forest (S.erase e) ↔ G.Forest S := by
  refine ⟨fun hf => ?_,fun hf => hf.mono (Finset.erase_subset _ _)⟩
  obtain ⟨heS,hx⟩ := (edge_mem G S x e).mp (by simp [he])
  rw [←Finset.insert_erase heS]
  apply hf.insert_of_not_spans
  intro h
  let c (v : ℕ) := decide (v = x)
  have hc (i) (hi : i ∈ S.erase e) : ¬ G.Cross c i := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
    have hh : ¬ (G.src i = x ∨ G.dst i = x) := by
      intro ha
      exact hne (by simpa [he] using (edge_mem G S x i).mpr ⟨hm,ha⟩)
    simp [LGraph.Cross,c,(not_or.mp hh).1,(not_or.mp hh).2]
  apply h c hc
  rcases hx with rfl | rfl <;> simp [LGraph.Cross,c,hg e,(hg e).symm]

end GraphicMI.Ram.Peel
