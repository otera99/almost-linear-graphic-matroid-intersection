module

public import GraphicMI.Ram.RawInput
public import GraphicMI.Ram.SplitCheck

/-!
The trusted input stores the sign and magnitude of -a. Compare X+Y
with 2A-a in the same representation. Guard both alleged prices before
adding so that even the largest malformed words cannot overflow.
-/

@[expose] public section
namespace GraphicMI.Ram.Raw.Check
open WordRAM WordRAM.Sep WordRAM.Std SplitCheck

wram_def guard (m,A,sg,sz,left,right,mask) {
  for i in 0 .. m {
    if 1 < mem[mask+i] { return 0 }
    if A+A < mem[left+i] { return 0 }
    if A+A < mem[right+i] { return 0 }
    if mem[left+i]+mem[right+i] == A+A+(1-mem[sg+i])*mem[sz+i]-mem[sg+i]*mem[sz+i] {
      skip
    } else { return 0 }
  }
  return 1
}

variable {m w f : ℕ} {p : Program} (a : Fin m → ℤ) (A : ℕ) (x y b : Fin m → ℕ)

def bounded (j : ℕ) := ∀ i : Fin m, i.val < j → x i ≤ 2*A ∧ y i ≤ 2*A

def good (j : ℕ) :=
  ok A (codes (.refl _) A a) x y b j ∧ bounded A x y j

theorem bounded_iff : bounded A x y m ↔ ∀ v ∈ (SplitCheck.fields x y b).take (m+m), v ≤ 2*A := by
  rw [SplitCheck.fields,← show (List.ofFn x ++ List.ofFn y).length = m+m by simp,List.take_left]
  simp only [List.mem_append,List.mem_ofFn,bounded]
  constructor
  · rintro h _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (h i i.isLt).1
    · exact (h i i.isLt).2
  exact fun h i _ => ⟨h _ (.inl ⟨i,rfl⟩),h _ (.inr ⟨i,rfl⟩)⟩

theorem good_succ {i : ℕ} (hi : i < m) (h : good a A x y b i)
    (hb : b ⟨i,hi⟩ ≤ 1) (hx : x ⟨i,hi⟩ ≤ 2*A) (hy : y ⟨i,hi⟩ ≤ 2*A)
    (he : x ⟨i,hi⟩ + y ⟨i,hi⟩ = codes (.refl _) A a ⟨i,hi⟩ + A) :
    good a A x y b (i+1) := by
  refine ⟨ok_succ _ _ _ _ _ _ hi h.1 hb he,?_⟩
  intro j hj
  obtain hj'|hj' := Nat.lt_succ_iff_lt_or_eq.mp hj
  · exact h.2 j hj'
  have : j = ⟨i,hi⟩ := Fin.ext hj'
  subst j
  exact ⟨hx,hy⟩

theorem arithmetic (ha : ∀ i, (a i).natAbs ≤ A) (i : ℕ) (hi : i < m) :
    let s := (Perturb.signs (-a))[i]'(by simp [hi])
    let u := (Perturb.mags (-a))[i]'(by simp [hi])
    s*u ≤ A ∧ (1-s)*u ≤ A ∧ A+A+(1-s)*u-s*u = codes (.refl _) A a ⟨i,hi⟩ + A := by
  have := ha ⟨i,hi⟩
  simp only [Perturb.signs,Perturb.mags,Perturb.sign,List.getElem_ofFn,
    Pi.neg_apply,Int.natAbs_neg,codes,Equiv.refl_apply]
  split <;> simp <;> omega

noncomputable def guardSpec : Spec Unit where
  pre _ args := ⨆ (sg : ℕ) (sz : ℕ) (left : ℕ) (right : ℕ) (mask : ℕ),
    ⌜args = [m,A,sg,sz,left,right,mask]⌝ *
      Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
      Assn.list left (List.ofFn x) * Assn.list right (List.ofFn y) * Assn.list mask (List.ofFn b)
  post _ args t := ⨆ (sg : ℕ) (sz : ℕ) (left : ℕ) (right : ℕ) (mask : ℕ),
    ⌜args = [m,A,sg,sz,left,right,mask] ∧ t = bit (good a A x y b m)⌝ *
      Assn.list left (List.ofFn x) * Assn.list right (List.ofFn y) * Assn.list mask (List.ofFn b)

set_option maxHeartbeats 1800000 in
theorem guard_meets (ha : ∀ i, (a i).natAbs ≤ A) (hw : 4*A+1 < 2^w)
    (hp : p.procs[f]? = some guard) :
    Meets w p f ((guardSpec a A x y b).withCost fun _ _ => 110*m+30) := by
  have h0 : good a A x y b 0 := ⟨fun i hi => by omega,fun i hi => by omega⟩
  have h₁ : (List.ofFn x).length = m := List.length_ofFn
  have h₂ : (List.ofFn y).length = m := List.length_ofFn
  have h₃ : (List.ofFn b).length = m := List.length_ofFn
  have h₄ := Perturb.signs_length (-a)
  have h₅ := Perturb.mags_length (-a)
  sep_enter aux
  sep_for fun i => ⟨[m,A,sg,sz,left,right,mask,i], i ≤ m ∧ good a A x y b i,
    90*(m-i)+4, [Assn.list sg (Perturb.signs (-a)),Assn.list sz (Perturb.mags (-a)),
      Assn.list left (List.ofFn x),Assn.list right (List.ofFn y),Assn.list mask (List.ofFn b)]⟩
  · obtain ⟨hs,ht,he⟩ := arithmetic a A ha i hhi
    sep_step
    · simp only [List.getElem_ofFn] at hcond
      have hh := bit_no (show ¬good a A x y b m from fun h => hcond.not_ge (h.1 ⟨i,hhi⟩ hhi).1)
      sep_run
    iterate 2 sep_step
    · simp only [List.getElem_ofFn] at hcond_1
      have hh := bit_no (show ¬good a A x y b m from fun h => by
        have := (h.2 ⟨i,hhi⟩ hhi).1; omega)
      sep_run
    iterate 2 sep_step
    · simp only [List.getElem_ofFn] at hcond_2
      have hh := bit_no (show ¬good a A x y b m from fun h => by
        have := (h.2 ⟨i,hhi⟩ hhi).2; omega)
      sep_run
    iterate 2 sep_step
    · rw [he] at hcond_3
      simp only [List.getElem_ofFn] at hcond hcond_1 hcond_2 hcond_3
      sep_run
      exact good_succ a A x y b hhi hinv_1 hcond (by omega) (by omega) hcond_3
    · rw [he] at hcond_3
      simp only [List.getElem_ofFn] at hcond_3
      have hh := bit_no (show ¬good a A x y b m from fun h => hcond_3 (h.1 ⟨i,hhi⟩ hhi).2)
      sep_run
  · have hh := bit_yes hinv_1
    sep_run

end GraphicMI.Ram.Raw.Check
