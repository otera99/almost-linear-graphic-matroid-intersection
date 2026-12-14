module

public import GraphicMI.Ram.SplitCheckMain
public import GraphicMI.Ram.KruskalCost

/-! Standalone execution on any certificate payload, even malformed words. -/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM WordRAM.Sep WordRAM.Std

variable {n r m d : ℕ} (L : LGraph (Fin n) (Fin m)) (R : LGraph (Fin r) (Fin m))
  (B : ℕ) (a : Fin m → ℕ) (raw : List ℕ)

private theorem max_ge (xs : List ℕ) (t : ℕ) (h : t ∈ xs) : t ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem fits :
    let xs := input L R B a raw
    let M := xs.foldr max 0
    let W := 2 ^ wordSize 4 xs
    8 < W ∧ 4+m*8 < W ∧ xs.length + (extra n m + extra r m) < W ∧
      limit m M < W ∧ M+M < W := by
  let xs := input L R B a raw
  let M := xs.foldr max 0
  let t := xs.length + M + 2
  have hn : n ≤ M := max_ge xs n (by simp [xs,input])
  have hr : r ≤ M := max_ge xs r (by simp [xs,input])
  have hlen : xs.length = 4+5*m+raw.length := input_length ..
  have ht : 6 ≤ t := by unfold t; omega
  have h₁ : m+1 ≤ t := by unfold t; omega
  have h₂ : M ≤ t := by unfold t; omega
  have hw : t^4 < 2 ^ wordSize 4 xs := pow_lt_two_pow_wordSize (by decide) xs
  have h₃ : 31*t ≤ t^4 := by
    rw [show (4 : ℕ) = 3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_right t ((show 31 ≤ 6^3 by decide).trans (Nat.pow_le_pow_left ht 3))
  have hℓ : limit m M ≤ t^4 := by
    have he : (m+1) * cap m M ≤ t * (t*t + 1) :=
      Nat.mul_le_mul h₁ (Nat.add_le_add_right (Nat.mul_le_mul h₁ h₂) _)
    unfold limit
    have ha := Nat.mul_le_mul_right (t^3) (show 4 ≤ t by omega)
    have hb : t ≤ t^3 := Nat.le_self_pow (by decide) _
    nlinarith
  have hl : xs.length + (extra n m + extra r m) ≤ 31*t := by
    unfold extra space t
    omega
  exact ⟨(show 8 ≤ 31*t by omega).trans_lt (h₃.trans_lt hw),
    (show 4+m*8 ≤ 31*t by omega).trans_lt (h₃.trans_lt hw),
    hl.trans_lt (h₃.trans_lt hw),hℓ.trans_lt hw,
    (show M+M ≤ 31*t by omega).trans_lt (h₃.trans_lt hw)⟩

theorem main_meets :
    let xs := input L R B a raw
    Meets (wordSize 4 xs) prog 0 (inputSpec xs (extra n m + extra r m)
      [bit (accepts L R B a raw)] (budget n r m)) := by
  obtain ⟨hw,hcmp,hs,hl,hm⟩ := fits L R B a raw
  by_cases hr : raw.length = m+m+m
  · obtain ⟨x,y,b,rfl⟩ := exists_fields hr
    exact fields_meets L R B a x y b hw hs hl hm
      (max_ge _ _ (by simp [input]))
      (fun i => max_ge _ _ (by simp [input]))
      (fun i => max_ge _ _ (by simp [input,fields]))
      (fun i => max_ge _ _ (by simp [input,fields]))
  · exact invalid_meets L R B a hcmp hw raw hr

theorem budget_le (hn : n ≤ 2*m) (hr : r ≤ 2*m) :
    budget n r m + 2 ≤ 13000 * (m+1) * (Nat.log 2 (m+2)+1) := by
  have h (s : ℕ) : cost s m + 2 = kruskalBound s m + 145*m + 250 := by
    unfold cost kruskalCost msortCost scanCost ufFindCost kruskalBound
    ring
  unfold budget
  nlinarith [h n,h r,kruskalBound_le hn,kruskalBound_le hr]

theorem runs (hn : n ≤ 2*m) (hr : r ≤ 2*m) (ω : ℕ → Bool) :
    let xs := input L R B a raw
    ∃ t, RunsTo (wordSize 4 xs) prog xs ω [bit (accepts L R B a raw)] t ∧
      t ≤ 13000 * (m+1) * (Nat.log 2 (m+2)+1) := by
  obtain ⟨_,_,hs,_⟩ := fits L R B a raw
  obtain ⟨t,ht,hk⟩ := runsTo_inputSpec (main_meets L R B a raw) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) (by simp) ω
  exact ⟨t,ht,hk.trans (budget_le hn hr)⟩

/-- Width on arbitrary, possibly ill-formed payloads bounded in length
and magnitude. The execution theorem above does not need these bounds. -/
theorem bits (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hb : B ≤ (m+2)^d)
    (ha : ∀ i, a i ≤ 2*(m+2)^d) (hl : raw.length ≤ m+m+m)
    (hraw : ∀ z ∈ raw, z ≤ 2*(m+2)^d) :
    wordSize 4 (input L R B a raw) ≤ 4 * ((d+4)*(Nat.log 2 (m+2)+1)+1) := by
  have hmax : ∀ xs : List ℕ, (∀ i ∈ xs, i ≤ 2*m + 2*(m+2)^d) →
      xs.foldr max 0 ≤ 2*m + 2*(m+2)^d := by
    intro xs h
    induction xs with
    | nil => simp
    | cons i xs ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  have hx := hmax (input L R B a raw) (by
    intro i hi
    simp [input,srcCells,dstCells] at hi
    rcases hi with rfl | rfl | rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ |
      ⟨i,rfl⟩ | ⟨i,rfl⟩ | he
    all_goals first | omega | exact (ha i).trans (Nat.le_add_left _ _) |
      exact (hraw _ he).trans (Nat.le_add_left _ _))
  have hsize : (input L R B a raw).length + (input L R B a raw).foldr max 0 + 2 ≤
      (m+2)^(d+4) := by
    have hd : 1 ≤ (m+2)^d := Nat.one_le_pow d _ (by omega)
    have hp : 8 + 10*m ≤ (m+2)^4 := by
      nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^4)]
    rw [input_length,pow_add]
    nlinarith
  have he : (m+2)^(d+4) ≤ 2^((d+4)*(Nat.log 2 (m+2)+1)) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)).le _
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hsize.trans he)).trans_eq
    (Nat.log_pow (by decide) _)) 1

end GraphicMI.Ram.SplitCheck
