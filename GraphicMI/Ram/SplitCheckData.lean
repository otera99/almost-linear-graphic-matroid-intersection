module

public import GraphicMI.Ram.ScoreMain
public import GraphicMI.Ram.RestrictOrder

/-!
# Checking a signed price split via two optimum values

For each graph we maximize (m+1)u + 1_F, with F the proposed support.
If this value is attained on F, then every maximizing forest contains F.
This checks independence and optimality of F simultaneously, even for
zero prices, negative prices, parallel edges and loops.
-/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck

variable {m n : ℕ} {V E : Type*} [DecidableEq E]

def Best (G : LGraph V E) (u : E → ℤ) (F : Finset E) :=
  G.Forest F ∧ ∀ T, G.Forest T → (∑ e ∈ T, u e) ≤ ∑ e ∈ F, u e

def boost (m : ℕ) (u : E → ℤ) (F : Finset E) (e : E) : ℤ :=
  ((m : ℤ)+1) * u e + if e ∈ F then 1 else 0

theorem sum_boost (m : ℕ) (u : E → ℤ) (F T : Finset E) :
    (∑ e ∈ T, boost m u F e) =
      ((m : ℤ)+1) * (∑ e ∈ T, u e) + ((T ∩ F).card : ℤ) := by
  simp [boost,Finset.sum_add_distrib,Finset.mul_sum]

theorem best_iff {G : LGraph V E} {F T : Finset E} {u : E → ℤ}
    (hf : F.card ≤ m) (ht : Best G (boost m u F) T) :
    Best G u F ↔ (∑ e ∈ T, boost m u F e) = ∑ e ∈ F, boost m u F e := by
  have hb : (F.card : ℤ) ≤ m := by exact_mod_cast hf
  have hx : ((T ∩ F).card : ℤ) ≤ F.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  constructor
  · intro h
    refine le_antisymm ?_ (ht.2 F h.1)
    rw [sum_boost,sum_boost,Finset.inter_self]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.2 T ht.1) (by omega)) hx
  · intro he
    have hu (J : Finset E) (hj : G.Forest J) : (∑ e ∈ J, u e) ≤ ∑ e ∈ F, u e := by
      have hh := (ht.2 J hj).trans_eq he
      rw [sum_boost,sum_boost,Finset.inter_self] at hh
      by_contra! hl
      have := mul_le_mul_of_nonneg_left
        (show (∑ e ∈ F, u e) + 1 ≤ ∑ e ∈ J, u e by omega)
        (show 0 ≤ (m : ℤ)+1 by omega)
      rw [mul_add,mul_one] at this
      omega
    have hl := mul_le_mul_of_nonneg_left (hu T ht.1) (show 0 ≤ (m : ℤ)+1 by omega)
    rw [sum_boost,sum_boost,Finset.inter_self] at he
    have hsub : T ∩ F = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact ⟨ht.1.mono (hsub ▸ Finset.inter_subset_left),hu⟩

def cap (m B : ℕ) := (m+1) * B + 1

variable (H : LGraph (Fin n) (Fin m)) (S : Finset (Fin m)) (x : Fin m → ℕ) (B : ℕ)

/-- A raw word x represents the signed price B − x. -/
def key (i : Fin m) := (m+1) * x i + if i ∈ S then 0 else 1

def charge (i : Fin m) := if i ∈ S then key S x i else cap m B

def total (j : ℕ) := ∑ i ∈ earlier j, charge S x B i

def matchesScore :=
  subtotal H (key S x) (cap m B) m + total S x B m = m * cap m B

theorem charge_sum (i : Fin m) :
    (cap m B : ℤ) - charge S x B i =
      if i ∈ S then (cap m B : ℤ) - key S x i else 0 := by
  by_cases hi : i ∈ S <;> simp [charge,hi]

theorem match_iff {G : LGraph V E} {v : Fin n ↪ V} {f : Fin m ≃ E}
    (h : Presents G H v f.toEmbedding) (u : E → ℤ)
    (hu : ∀ i, u (f i) = (B : ℤ) - x i) :
    matchesScore H S x B ↔ Best G u (S.map f.toEmbedding) := by
  let F := S.map f.toEmbedding
  let b := boost m u F
  let k := key S x
  let g := (permute k).trans f.toEmbedding
  let T := ((selected (reordered H k) m).map g).filter (fun e => 0 < b e)
  have hkey (i : Fin m) : b (f i) = (cap m B : ℤ) - k i := by
    simp only [b,boost,hu,F,k,key,cap]
    have hi : f i ∈ S.map f.toEmbedding ↔ i ∈ S := Finset.mem_map' _
    simp only [hi]
    split <;> push_cast <;> ring
  have ht : Best G b T := by
    apply (presents_reordered H k h).weighted_int
    · intro i j hij _
      change b (f (permute k j)) ≤ b (f (permute k i))
      rw [hkey,hkey]
      exact sub_le_sub_left (by exact_mod_cast permute_mono k hij) _
    · intro e _
      exact (f.surjective.comp (Finite.surjective_of_injective (permute k).injective)) e
  have he : (∑ e ∈ T, b e) = (subtotal H k (cap m B) m : ℤ) := by
    rw [subtotal_eq,Nat.cast_sum,Finset.sum_filter,Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if 0 < b (f (permute k i)) then b (f (permute k i)) else 0) = _
    rw [hkey]
    split <;> omega
  have hf : (∑ e ∈ F, b e) = (m : ℤ) * cap m B - total S x B m := by
    rw [total,earlier_all,Nat.cast_sum]
    have hm : (m : ℤ) * cap m B = ∑ _i : Fin m, (cap m B : ℤ) := by simp
    rw [hm,← Finset.sum_sub_distrib,Finset.sum_map]
    simp only [charge_sum,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_congr rfl fun i _ => hkey i
  have hs : F.card ≤ m := by simpa [F] using S.card_le_univ
  rw [best_iff hs ht,he,hf]
  change subtotal H k (cap m B) m + total S x B m = _ ↔ _
  omega

end GraphicMI.Ram.SplitCheck
