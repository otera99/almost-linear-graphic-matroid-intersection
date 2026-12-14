module

public import GraphicMI.Ram.PriceDistances

/-! Word sizes for both stages of the price readout. -/

@[expose] public section

namespace GraphicMI.Ram.PriceColumns
open WordRAM Difference

variable {N d n m : ℕ}

private theorem width (xs : List ℕ) (hlen : xs.length ≤ 10*(N+2)^d)
    (h : ∀ x ∈ xs, x ≤ 3*(N+2)^d) :
    wordSize 2 xs ≤ 2*((d+4)*(Nat.log 2 (N+2)+1)+1) := by
  have hm : xs.foldr max 0 ≤ 3*(N+2)^d := by
    clear hlen
    induction xs with
    | nil => simp
    | cons x l ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun _ hh => h _ (List.mem_cons_of_mem _ hh))
  have ht : xs.length + xs.foldr max 0 + 2 ≤ (N+2)^(d+4) := by
    have hd : 1 ≤ (N+2)^d := Nat.one_le_pow d _ (by omega)
    have he : 16 ≤ (N+2)^4 := Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 4
    rw [pow_add]
    nlinarith
  have hp : (N+2)^(d+4) ≤ 2^((d+4)*(Nat.log 2 (N+2)+1)) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+2)).le _
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (ht.trans hp)).trans_eq
    (Nat.log_pow (by decide) _)) 1

theorem source_width {V W E X Y A : Type*} [DecidableEq V] [DecidableEq W]
    (G : LGraph V E) (H : LGraph W E) (f : Fin m ≃ E)
    (M : RoutingNetwork (G.Live H) X A) (ι : Option (X ⊕ Y) ≃ Fin n)
    (π : X ⊕ Y → ℤ) (B : ℕ) (a : E → ℤ) (F : Finset E)
    (hn : n ≤ (N+2)^d) (hm : m ≤ (N+2)^d) (hb : B ≤ (N+2)^d)
    (ha : ∀ i, (a i).natAbs ≤ B) (hp : ∀ v, (π v).natAbs ≤ (N+2)^d) :
    wordSize 2 (source G H f M ι π B a F) ≤ 2*((d+4)*(Nat.log 2 (N+2)+1)+1) := by
  have hd : 1 ≤ (N+2)^d := Nat.one_le_pow d _ (by omega)
  apply width
  · rw [source,input_length]
    omega
  · intro x hx
    simp only [source,input,List.mem_append,List.mem_ofFn,Restrict.bitmap,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | (rfl | rfl | rfl)
    · have := SplitCheck.codes_bound f B a ha i
      omega
    · have := address_lt G H f M ι i
      omega
    · split <;> omega
    · unfold distances
      cases ι.symm i with
      | none => simp [CostNetwork.withSource]
      | some v =>
        have := hp v
        simp only [CostNetwork.withSource]
        omega
    all_goals omega

theorem network_width {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (P : CostNetwork V A) (ι : Option V ≃ Fin n) (σ : (A ⊕ V) ≃ Fin m)
    (U : ℕ) (g : A ⊕ V → ℕ) (hf : P.augmented.Sends (CostNetwork.supply V) g)
    (hn : n ≤ (N+2)^d) (hm : m ≤ (N+2)^d) (hu : U ≤ (N+2)^d)
    (hc : ∀ i, (P.cost i).natAbs ≤ (N+2)^d) :
    wordSize 2 (network P ι σ U (P.augmented.arcValues ι σ g)) ≤
      2*((d+4)*(Nat.log 2 (N+2)+1)+1) := by
  have hd : 1 ≤ (N+2)^d := Nat.one_le_pow d _ (by omega)
  have he : Fintype.card V + 1 = n := by
    simpa using Fintype.card_congr ι
  have hcost (i : A ⊕ V) : (P.augmented.cost i).natAbs ≤ (N+2)^d := by
    cases i with
    | inl i => exact hc i
    | inr v => exact Nat.zero_le _
  have hg (i : A ⊕ V) : g i ≤ Fintype.card V := by
    apply (hf.1 i).trans
    cases i with
    | inl i =>
      exact (Nat.mul_le_mul_left _ (min_le_right (P.cap i) 1)).trans_eq (Nat.mul_one _)
    | inr v => exact le_rfl
  rw [network_eq]
  apply width
  · rw [Arcs.input_length]
    omega
  · intro x hx
    simp only [Arcs.input,List.mem_append,List.mem_replicate,Arcs.fromCells,Arcs.toCells,
      List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((((⟨_,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) |
      (rfl | rfl | rfl | rfl)
    all_goals first | omega | (simp only [arcs]; have := hcost (σ.symm i); have := hg (σ.symm i); omega)

end GraphicMI.Ram.PriceColumns
