module

public import GraphicMI.Ram.PackContract
public import GraphicMI.Ram.NormalizeSources
import Mathlib.Tactic.Linarith

/-! Fix the presentation of the nonloop edges before drawing any bits.
Every feasible packing already lies in this restriction, even when all
edges are loops. Thus no extra lifting of the receipts is necessary. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM CentroidRoots Fresh Fresh.Driver Normalize LGraph Sampling

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

variable {m n N b k A : ℕ} (G : LGraph (Fin n) (Fin m))
    (hm : m+m ≤ N) (hk : 2 ≤ k) (hu : k ≤ N) (a : Fin m → ℤ)

theorem exists_source (hm : m ≤ N) :
    Nonempty (Source (Child.graph G (live G G)) N) := by
  obtain ⟨S,t,hS,_⟩ := CentroidRoots.runs (Child.graph G (live G G)) le_rfl (fun _ => false)
  exact ⟨S,hS,left_loopless G G,Child.compact G _,by simpa using (live_le G G).trans hm⟩

noncomputable def localGraph (hz : m+m ≤ N) : Local G N :=
  restricted (by simpa [Fintype.card_sum] using hz : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (live G G) (Classical.choice (exists_source G ((Nat.le_add_right m m).trans hz)))

theorem covered {I : Finset (Fin m)} (h : G.Packing k I) : I ⊆ live G G := by
  intro i hi
  exact (mem_live G G i).mpr ⟨h.no_loop hi,h.no_loop hi⟩

def count (N b A m k : ℕ) :=
  (rounds N b A+2)*((Nat.clog 2 k-1+1)*m+(k-1))

theorem count_le {c : ℕ} (hc : c ≤ m) (hk' : k ≤ m) (h : m ≤ N) :
    count N b A c k ≤ (rounds N b A+3)*((Nat.clog 2 N+3)^2*(m+2)) := by
  have hkN := Nat.clog_mono_right 2 (hk'.trans h)
  have : Nat.clog 2 k-1+1 ≤ Nat.clog 2 N+1 := by omega
  apply Nat.mul_le_mul (by omega)
  have hi : Nat.clog 2 N+2 ≤ (Nat.clog 2 N+3)^2 :=
    (by omega : Nat.clog 2 N+2 ≤ Nat.clog 2 N+3).trans (Nat.le_self_pow (by decide) _)
  refine le_trans ?_ (Nat.mul_le_mul hi (by omega : m ≤ m+2))
  have h' := Nat.mul_le_mul this hc
  rw [Nat.add_mul (Nat.clog 2 N) 1] at h'
  rw [Nat.add_mul (Nat.clog 2 N) 2]
  omega

theorem envelope_count {c : ℕ} (hc : c ≤ m) (hk' : k ≤ m) (h : m ≤ N) (hN : 2 ≤ N) :
    count N b A c k ≤ envelope N (scaledRounds N b A) := by
  have he : rounds N b A = scaledRounds N b A := Nat.sub_add_cancel (ForestRound.scaled_positive hN b A)
  apply le_trans (count_le hc hk' h)
  rw [he]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))

theorem estimate (C : Machine N (b+1) A) (hA : 1 ≤ A) (ha : ∀ i, (a i).natAbs ≤ A)
    (hb : 0 < b) :
    let D := localGraph G hm
    let t := C.packTree D hk hu a
    Estimate (Fresh.attempt (C.s.sampler A) t) (Packed.Optimal a) (C.charge t)
      (count N (b+1) A D.m k) (N^b) := by
  intro D t
  have hd : k ≤ 2^(Nat.clog 2 k-1+1) := by
    rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)]
    exact Nat.le_pow_clog (by decide) _
  have hab : ∀ i, a i ≤ (A:ℤ) := fun i => by have := ha i; omega
  refine Fresh.estimate _ _ ?_ (pack_bad C.Q C.c (fixed G N (b+1) A) () D (C.s.sampler A)
    hk hu a (by have := C.s.big; omega) hA hab hd) (by omega) C.s.big hb
    (C.s.work (pack_bound _ _ _ _ _ _ _ _ _))
  unfold t Machine.packTree Fresh.pack
  apply split_all
  intro Z L R y he
  obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp he
  exact fun I hI => Z.dominates I (covered G hI) hI

end GraphicMI.Ram.PackTrial
