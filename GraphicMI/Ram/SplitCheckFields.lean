module

public import GraphicMI.Ram.SplitCheckSide
import Mathlib.Data.List.OfFn

/-!
# Raw price columns and support

The trusted weight and the two submitted prices use a common upper
bound B as their origin. For signed prices u and z their words are
X = B-u and Y = B-z. The exact signed equality u+z=a can thus be
tested by comparing the two unsigned sums X+Y and (B-a)+B.
-/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM WordRAM.Sep WordRAM.Std

variable {n r m M : ℕ} (L : LGraph (Fin n) (Fin m)) (R : LGraph (Fin r) (Fin m))
  (B : ℕ) (a x y b : Fin m → ℕ)

def fields := List.ofFn x ++ List.ofFn y ++ List.ofFn b

@[simp] theorem fields_length : (fields x y b).length = m+m+m := by simp [fields,Nat.add_assoc]

theorem fields_inj {x' y' b' : Fin m → ℕ} (h : fields x y b = fields x' y' b') :
    x = x' ∧ y = y' ∧ b = b' := by
  unfold fields at h
  have he := List.append_inj_left h (by simp)
  exact ⟨List.ofFn_injective (List.append_inj_left he (by simp)),
    List.ofFn_injective (List.append_inj_right he (by simp)),
    List.ofFn_injective (List.append_inj_right h (by simp))⟩

theorem exists_fields {raw : List ℕ} (h : raw.length = m+m+m) :
    ∃ x y b : Fin m → ℕ, raw = fields x y b := by
  have he : ∃ F : Fin (m+m+m) → ℕ, raw = List.ofFn F := by
    rw [← h]
    exact ⟨fun i => raw[i],List.ofFn_getElem.symm⟩
  obtain ⟨f,rfl⟩ := he
  rw [List.ofFn_add,List.ofFn_add]
  exact ⟨_,_,_,rfl⟩

def ok (j : ℕ) := ∀ i : Fin m, i.val < j → b i ≤ 1 ∧ x i + y i = a i + B

def support := Finset.univ.filter fun i => b i = 1

theorem support_eq (h : ok B a x y b m) : List.ofFn b = Restrict.bitmap (support b) := by
  apply congrArg List.ofFn
  funext i
  have := (h i i.isLt).1
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> omega

def valid := ok B a x y b m ∧ matchesScore L (support b) x B ∧ matchesScore R (support b) y B
def accepts (raw : List ℕ) := ∃ x y b, raw = fields x y b ∧ valid L R B a x y b

@[simp] theorem accepts_fields :
    accepts L R B a (fields x y b) ↔ valid L R B a x y b := by
  constructor
  · rintro ⟨x',y',b',he,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := fields_inj x y b he
    exact h
  · exact fun h => ⟨_,_,_,rfl,h⟩

wram_def check (m,lim,weight,left,right,mask) {
  for i in 0 .. m {
    if 1 < mem[mask+i] { return 0 }
    if mem[left+i]+mem[right+i] == mem[weight+i]+lim { skip } else { return 0 }
  }
  return 1
}

noncomputable def checkSpec : Spec Unit where
  pre _ args := ⨆ (weight : ℕ) (left : ℕ) (right : ℕ) (mask : ℕ),
    ⌜args = [m,B,weight,left,right,mask]⌝ *
    Assn.list weight (List.ofFn a) * Assn.list left (List.ofFn x) *
    Assn.list right (List.ofFn y) * Assn.list mask (List.ofFn b)
  post _ args r := ⨆ (weight : ℕ) (left : ℕ) (right : ℕ) (mask : ℕ),
    ⌜args = [m,B,weight,left,right,mask] ∧ r = bit (ok B a x y b m)⌝ *
    Assn.list left (List.ofFn x) * Assn.list right (List.ofFn y) * Assn.list mask (List.ofFn b)

theorem ok_succ (j : ℕ) (hj : j < m) (h : ok B a x y b j)
    (hb : b ⟨j,hj⟩ ≤ 1) (he : x ⟨j,hj⟩ + y ⟨j,hj⟩ = a ⟨j,hj⟩ + B) :
    ok B a x y b (j+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | hl
  · exact h i hl
  obtain rfl : i = ⟨j,hj⟩ := Fin.ext hl
  exact ⟨hb,he⟩

theorem check_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2^w)
    (hs : M + M < 2^w) (hB : B ≤ M) (ha : ∀ i, a i ≤ M)
    (hx : ∀ i, x i ≤ M) (hy : ∀ i, y i ≤ M)
    (hp : p.procs[f]? = some check) :
    Meets w p f ((checkSpec B a x y b).withCost fun _ _ => 55*m+25) := by
  have h0 : ok B a x y b 0 := by simp [ok]
  have h₀ : (List.ofFn a).length = m := List.length_ofFn
  have h₁ : (List.ofFn x).length = m := List.length_ofFn
  have h₂ : (List.ofFn y).length = m := List.length_ofFn
  have h₃ : (List.ofFn b).length = m := List.length_ofFn
  sep_enter aux
  sep_for fun i => ⟨[m,B,weight,left,right,mask,i], i ≤ m ∧ ok B a x y b i,
    44*(m-i)+4, [Assn.list weight (List.ofFn a),Assn.list left (List.ofFn x),
      Assn.list right (List.ofFn y),Assn.list mask (List.ofFn b)]⟩
  · have hl : (List.ofFn x)[i]'(by omega)+(List.ofFn y)[i]'(by omega) < 2^w := by
      simp only [List.getElem_ofFn]
      exact (Nat.add_le_add (hx _) (hy _)).trans_lt hs
    have hr : (List.ofFn a)[i]'(by omega)+B < 2^w := by
      simp only [List.getElem_ofFn]
      exact (Nat.add_le_add (ha _) hB).trans_lt hs
    sep_step
    · simp only [List.getElem_ofFn] at hcond
      have hh := bit_no (show ¬ok B a x y b m from fun he => hcond.not_ge (he ⟨i,hhi⟩ hhi).1)
      sep_run
    · iterate 2 sep_step
      · simp only [List.getElem_ofFn] at hcond hcond_1
        sep_run
        exact ok_succ B a x y b i hhi hinv_1 hcond hcond_1
      · simp only [List.getElem_ofFn] at hcond_1
        have hh := bit_no (show ¬ok B a x y b m from fun he => hcond_1 (he ⟨i,hhi⟩ hhi).2)
        sep_run
  · have hh := bit_yes hinv_1
    sep_run

end GraphicMI.Ram.SplitCheck
