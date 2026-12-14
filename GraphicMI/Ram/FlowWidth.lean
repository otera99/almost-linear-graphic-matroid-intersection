module

public import GraphicMI.Ram.FlowDriver
public import GraphicMI.Ram.FieldSize

/-! No side conditions on word width or free space remain in the
fixed-width implementation of each hosted solver invocation. -/

@[expose] public section
namespace GraphicMI.Ram
open MinCostFlow WordRAM Filter

namespace FlowDriver

def scale (D : ℕ) := 2 * (D+1) + 16

def widthBound (D : ℕ) := (scale D + 4) * scale D

theorem input_bound {I : Instance} {N D : ℕ} (hv : I.IsValid) (h : Controlled I N D) :
    (input N I).length + (input N I).foldr max 0 + 2 ≤ 100 * ((N+2)^(D+1)+2)^2 := by
  let M := (N+2)^(D+1)
  have hN : N ≤ M := (Nat.le_add_right N 2).trans
    (by simpa using Nat.pow_le_pow_right (show 0 < N+2 by omega) (show 1 ≤ D+1 by omega))
  obtain ⟨hn,hm,hu,hc⟩ := h
  have hf : (fields I).length ≤ 2+6*M := by rw [fields_length I hv]; unfold M; omega
  have hr := Field.rows_bound _ (field_magnitude hv hn hm hu hc)
  have hmax : (input N I).foldr max 0 ≤ 2+6*M := by
    apply fold_max_le
    intro x hx
    simp only [input,result,List.mem_cons,List.mem_append,List.mem_replicate] at hx
    rcases hx with rfl | rfl | rfl | ⟨_,rfl⟩ | hx
    · omega
    · change I.m ≤ M at hm
      omega
    · exact hf
    · omega
    · exact (hr x hx).trans (by omega)
  rw [input_length]
  change I.m ≤ M at hm
  change _ ≤ 100 * (M+2)^2
  nlinarith

theorem scale_bound (N D : ℕ) :
    100 * ((N+2)^(D+1)+2)^2 ≤ 2^(scale D * bits N) := by
  have hd := below N (D+1)
  have he : 1 ≤ 2^((D+1)*bits N) := Nat.one_le_two_pow
  calc
    _ ≤ 100 * (3 * 2^((D+1)*bits N))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 2^10 * (2^((D+1)*bits N))^2 := by rw [mul_pow]; omega
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have hp : 1 ≤ bits N := Nat.succ_pos _
      unfold scale
      nlinarith only [hp]

theorem input_room {N : ℕ} (s : ℕ) (x : List ℕ) (hx : N ∈ x) :
    2^(s * bits N)*16 ≤ 2^wordSize (s+4) x := by
  have hy : N + 2 ≤ x.length + x.foldr max 0 + 2 :=
    Nat.add_le_add_right ((le_fold_max hx).trans (Nat.le_add_left _ _)) _
  have hlog : bits N ≤ Nat.log 2 (x.length + x.foldr max 0 + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hy) _
  have h : s * bits N + 4 ≤ wordSize (s+4) x := by
    refine le_trans ?_ (Nat.mul_le_mul_left (s+4) hlog)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  exact (show 2^(s * bits N)*16 = 2^(s * bits N + 4) by rw [pow_add]; rfl).le.trans
    (Nat.pow_le_pow_right (by decide) h)

theorem size_limits (N D : ℕ) (I : Instance) (hv : I.IsValid) (h : Controlled I N D) :
    let w := wordSize (scale D+4) (input N I)
    w ≤ widthBound D * bits N ∧ 2^(scale D * bits N)*16 ≤ 2^w :=
  ⟨word_bound (scale D+4) N (D+1) (input N I) (input_bound hv h),
    input_room (scale D) (input N I) (show N ∈ input N I from List.mem_cons_self)⟩

end FlowDriver

open FlowDriver

set_option maxHeartbeats 700000 in
theorem Hosted.fixed {Q : Program} {c D N time : ℕ} {args : List Expr}
    {I : Instance} {out xs : List ℕ} (host : Hosted Q c D N args I out time)
    (hx : Readback I out xs) (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    let w := wordSize (scale D+4) (input N I)
    w ≤ widthBound D * bits N ∧
    ∀ ω, ∃ t, RunsTo w (prog Q c) (input N I) ω (result N I xs) t ∧ t ≤ time := by
  let w := wordSize (scale D+4) (input N I)
  have hv := host.1.1
  have h := host.2.1
  obtain ⟨hupp,hlow⟩ := size_limits N D I hv h
  have hs := scale_bound N D
  have hi := (input_bound hv h).trans hs
  obtain ⟨hn,hm,hu,hc⟩ := h
  have hk := (base_bound hv hn hm hu hc).trans hs
  have he := (encoding_bound I hv _ hn hm hu hc).trans hs
  have hd : D ≤ scale D := by unfold scale; omega
  have hsub := host.2.2.1.choose_spec.2.1.trans (Nat.mul_le_mul_right _ hd)
  have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide) hsub
  have hpos : 1 ≤ 2^(scale D * bits N) := Nat.one_le_two_pow
  have hu' := hu.trans ((below N (D+1)).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (show D+1 ≤ scale D by unfold scale; omega))))
  refine ⟨hupp,fun ω => runs host hx (hupp.trans hN) (by omega) (by omega) ?_
    (fun x hx => lt_two_pow_wordSize_of_mem (by omega) hx) ω⟩
  rw [pow_succ]
  omega

end GraphicMI.Ram
