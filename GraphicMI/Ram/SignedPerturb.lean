module

public import GraphicMI.Ram.Perturb
public import GraphicMI.Ram.Entry

/-!
# Integer perturbation as a standalone deterministic RAM program

The input starts with the global and local lengths, size bound,
range and cost flag. Each signed table is stored as two contiguous
columns. The local index and draw columns follow the original scores.
The output keeps the input and appends the signed flow prices.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb.Signed
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (priceP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  N := mem[2]
  R := mem[3]
  wt := mem[4]
  z := priceP(m,N,R,wt,5,5+n,5+n+n,5+n+n+m,len)
  return len+m+m
}

def prog : Program := ⟨[main 1,prepare]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> wram_no_rand

variable {n m w N R A : ℕ} (a : Fin n → ℤ) (id : Fin m → Fin n) (ξ : Fin m → Fin R)
  (flip : Bool)

def input (N : ℕ) := [n,m,N,R,flip.toNat] ++ signs a ++ mags a ++ indices id ++ draws ξ

def output (N : ℕ) :=
  input a id ξ flip N ++ signs (objective a id ξ flip N) ++ mags (objective a id ξ flip N)

@[simp] theorem input_length (N : ℕ) :
    (input a id ξ flip N).length = 5+n+n+m+m := by simp [input]; omega

@[simp] theorem output_length (N : ℕ) :
    (output a id ξ flip N).length = 5+n+n+m+m+m+m := by simp [output]; omega

theorem split_input (N : ℕ) :
    let L := (input a id ξ flip N).length
    Assn.list 0 (input a id ξ flip N ++ List.replicate (m+m) 0) =
      Assn.list 0 [n,m,N,R,flip.toNat] * Assn.list 5 (signs a) * Assn.list (5+n) (mags a) *
      Assn.list (5+n+n) (indices id) * Assn.list (5+n+n+m) (draws ξ) *
      Assn.list L (List.replicate m 0) * Assn.list (L+m) (List.replicate m 0) := by
  simp only [input,List.replicate_add,Assn.list_append,List.length_append,
    List.length_replicate,show [n,m,N,R,flip.toNat].length = 5 by rfl,
    signs_length,mags_length,indices_length,draws_length,zero_add,Nat.add_assoc,mul_assoc]

theorem split_output (N : ℕ) :
    let L := (input a id ξ flip N).length
    let y := objective a id ξ flip N
    Assn.list 0 (output a id ξ flip N) =
      Assn.list 0 [n,m,N,R,flip.toNat] * Assn.list 5 (signs a) * Assn.list (5+n) (mags a) *
      Assn.list (5+n+n) (indices id) * Assn.list (5+n+n+m) (draws ξ) *
      Assn.list L (signs y) * Assn.list (L+m) (mags y) := by
  simp only [output,input,Assn.list_append,List.length_append,
    show [n,m,N,R,flip.toNat].length = 5 by rfl,
    signs_length,mags_length,indices_length,draws_length,zero_add,Nat.add_assoc]

set_option maxHeartbeats 1200000 in
theorem main_meets_at {p : Program} {f g : ℕ} (hp : p.procs[f]? = some (main g))
    (hq : p.procs[g]? = some prepare) (hN : 0 < N) (ha : ∀ i, (a i).natAbs ≤ A)
    (hs : (input a id ξ flip N).length + (m+m) < 2^w)
    (hscale : N*R+1 < 2^w) (hmax : bound N R A < 2^w) :
    Meets w p f (inputSpec (input a id ξ flip N) (m+m) (output a id ξ flip N)
      (100*m+120)) := by
  have hlen := input_length a id ξ flip N
  have hlen' := output_length a id ξ flip N
  have ht := prepare_meets a id ξ flip hq hN ha
    (by omega : 1 < 2^w) hscale hmax
  sep_enter
  sep_apply split_input a id ξ flip N
  iterate 5 sep_step
  subst n_1 m_1 N_1 R_1 wt
  sep_step from (List.replicate m 0,List.replicate m 0)
  sep_apply (split_output a id ξ flip N).symm
  sep_run

theorem main_meets (hN : 0 < N) (ha : ∀ i, (a i).natAbs ≤ A)
    (hs : (input a id ξ flip N).length + (m+m) < 2^w)
    (hscale : N*R+1 < 2^w) (hmax : bound N R A < 2^w) :
    Meets w prog 0 (inputSpec (input a id ξ flip N) (m+m) (output a id ξ flip N)
      (100*m+120)) :=
  main_meets_at a id ξ flip (g := 1) rfl rfl hN ha hs hscale hmax

variable {b d : ℕ} (ξ : Fin m → Fin (perturbRange N b))

theorem program_fits (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (ha : ∀ i, (a i).natAbs ≤ N^d) (hw : width N b d ≤ w) :
    (input a id ξ flip N).length + (m+m) < 2^w ∧ ∀ x ∈ input a id ξ flip N, x < 2^w := by
  have hh : Nat.log 2 N + 1 + 4 ≤ w := by
    unfold width at hw
    have h := Nat.mul_le_mul_right (Nat.log 2 N + 1) (show 5 ≤ b+d+8 by omega)
    omega
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [pow_add] at hv
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hfit : 5+6*N < 2^w := by omega
  have hf := width_fits (b := b) hN (le_refl (N^d))
  have hb := hf.2.2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have hu : N^d ≤ (N*perturbRange N b+1)*(N^d) := Nat.le_mul_of_pos_left (N^d) (Nat.succ_pos (N*perturbRange N b))
  unfold bound at hb
  refine ⟨by rw [input_length]; omega,?_⟩
  intro x hx
  have hw' : flip.toNat ≤ 1 := by cases flip <;> decide
  simp [input,signs,mags,indices,draws] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  all_goals try omega
  · unfold sign; split <;> omega
  · exact (ha i).trans_lt (by omega)

theorem runs (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (ha : ∀ i, (a i).natAbs ≤ N^d) (hw : width N b d ≤ w) (ω : ℕ → Bool) :
    ∃ t, RunsTo w prog (input a id ξ flip N) ω (output a id ξ flip N) t ∧ t ≤ 100*m+122 := by
  obtain ⟨hs,hxs⟩ := program_fits a id flip ξ hN hn hm ha hw
  obtain ⟨_,hv,hb⟩ := width_fits (b := b) hN (le_refl (N^d))
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  exact runsTo_inputSpec (main_meets a id ξ flip (by omega) ha hs (hv.trans_le h)
    (hb.trans_le h)) hs hxs (by rw [output_length]; omega) ω

end GraphicMI.Ram.Perturb.Signed
