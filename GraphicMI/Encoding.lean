module

public import MinCostFlow.Statement.Main
public import GraphicMI.Digits
import Mathlib.Tactic.Ring

/-! Bounding the size parameter used to choose the word width of the flow solver. -/

public section

namespace GraphicMI

open MinCostFlow

private theorem sum_bound {α : Type*} {xs : List α} {f : α → ℕ} {N M : ℕ}
    (hlen : xs.length ≤ N) (h : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ N * M := by
  induction xs generalizing N with
  | nil => simp
  | cons x xs ih =>
    cases N with
    | zero => simp at hlen
    | succ n =>
      rw [List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm _ M]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih (Nat.le_of_succ_le_succ hlen) fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem bits_bound {N : ℕ} {z : ℤ} (hz : z.natAbs ≤ N) :
    intBits z ≤ N + 2 :=
  Nat.add_le_add_right ((Nat.log_le_self 2 _).trans hz) _

private theorem edge_bound {k N : ℕ} (hk : 0 < k) (e : Edge)
    (ht : e.tail ≤ N) (hh : e.head ≤ N)
    (hl : e.lower.natAbs ≤ N) (hu : e.upper.natAbs ≤ N) (hc : e.cost.natAbs ≤ N) :
    e.bits ≤ 5 * (N + 2) ∧ (e.encode k).length ≤ 5 * (N + 2) ∧
      ∀ x ∈ e.encode k, x ≤ N + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Edge.bits
    have h₁ := bits_bound (z := e.tail) (N := N) (by simpa using ht)
    have h₂ := bits_bound (z := e.head) (N := N) (by simpa using hh)
    have h₃ := bits_bound hl
    have h₄ := bits_bound hu
    have h₅ := bits_bound hc
    omega
  · simp only [Edge.encode, List.length_cons, List.length_append]
    have h₁ := enc_len hk _ hl
    have h₂ := enc_len hk _ hu
    have h₃ := enc_len hk _ hc
    omega
  · intro x hx
    simp only [Edge.encode, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | (h | h) | h
    · exact ht.trans (Nat.le_succ _)
    · exact hh.trans (Nat.le_succ _)
    · exact enc_mem hk _ hl h
    · exact enc_mem hk _ hu h
    · exact enc_mem hk _ hc h

/-- A polynomial bound on the quantity inside the logarithm in
`WordRAM.wordSize`. This estimate is only used to bound the word width. -/
theorem encoding_bound (I : Instance) (valid : I.IsValid) (N : ℕ)
    (hn : I.n ≤ N) (hm : I.m ≤ N) (hu : I.maxCapacity ≤ N) (hc : I.maxCost ≤ N) :
    I.encode.length + I.encode.foldr max 0 + 2 ≤ 100 * (N + 2)^2 := by
  have hk : 0 < I.limbWidth := Nat.succ_pos _
  have hd : I.demand.length ≤ N := valid.2.trans_le hn
  have demands (z : ℤ) (hz : z ∈ I.demand) : z.natAbs ≤ N := by
    apply le_trans _ hu
    exact le_fold_max (List.mem_append_right _ (List.mem_map_of_mem hz))
  have edges (e : Edge) (he : e ∈ I.edges) :
      e.bits ≤ 5 * (N + 2) ∧ (e.encode I.limbWidth).length ≤ 5 * (N + 2) ∧
        ∀ x ∈ e.encode I.limbWidth, x ≤ N + 1 := by
    have cap : max e.lower.natAbs e.upper.natAbs ≤ N := by
      apply le_trans _ hu
      exact le_fold_max (List.mem_append_left _ (List.mem_map_of_mem he))
    have cost : e.cost.natAbs ≤ N := by
      apply le_trans _ hc
      exact le_fold_max (List.mem_map_of_mem he)
    obtain ⟨ht, hh⟩ := valid.1 e he
    exact edge_bound hk e (ht.le.trans hn) (hh.le.trans hn)
      (le_max_left _ _ |>.trans cap) (le_max_right _ _ |>.trans cap) cost
  have he : I.edges.length ≤ N := hm
  have width : I.limbWidth ≤ 2 * (N + 2) + N * (5 * (N + 2)) + N * (N + 2) + 1 := by
    apply Nat.add_le_add_right ((Nat.log_le_self 2 I.bitLength).trans _) 1
    unfold Instance.bitLength
    have a := bits_bound (z := I.n) (N := N) (by simpa using hn)
    have b := bits_bound (z := I.m) (N := N) (by simpa using hm)
    have c := sum_bound (f := Edge.bits) he (fun e h => (edges e h).1)
    have d := sum_bound (f := intBits) hd (fun z h => bits_bound (demands z h))
    omega
  have len : I.encode.length ≤ 3 + N * (5 * (N + 2)) + N * (N + 2) := by
    simp only [Instance.encode, List.length_cons, List.length_append, List.length_flatMap]
    have a := sum_bound (f := fun e => (Edge.encode I.limbWidth e).length) he
      (fun e h => (edges e h).2.1)
    have b := sum_bound (f := fun z => (encodeInt I.limbWidth z).length) hd
      (fun z h => enc_len hk z (demands z h))
    omega
  have words : I.encode.foldr max 0 ≤ I.limbWidth + N + 1 := by
    apply fold_max_le
    intro x hx
    simp only [Instance.encode, List.mem_cons, List.mem_append, List.mem_flatMap] at hx
    rcases hx with rfl | rfl | rfl | ⟨e, he', h⟩ | ⟨z, hz, h⟩
    · omega
    · omega
    · omega
    · have := (edges e he').2.2 x h
      omega
    · have := enc_mem hk z (demands z hz) h
      omega
  ring_nf at width len ⊢
  omega

end GraphicMI
