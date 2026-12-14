module

public import GraphicMI.Ram.FreshRecursion

/-! # Corollary 4. The final verifier returns two indexed forest lists. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph Adaptive
open scoped ENNReal

set_option maxHeartbeats 1900000
set_option maxRecDepth 3200

variable {N b A k l n m r j out base ans dst q : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (C : Machine N b A) (X : CentroidRoots.Source G N) (Y : CentroidRoots.Source H N)
    (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N) (name : Fin m → ℕ)
    {σ : Bits} {z : Option (G.DoublePacking H k l)}

noncomputable def pairReceipt (dst : ℕ) : Option (G.DoublePacking H k l) → Assn
  | none => junk
  | some B => receipt name dst (some B.left) * receipt name (dst+2*k) (some B.right)

theorem pair_combine (I : Finset (Fin m)) (L : Option (G.Blocks k I))
    (R : Option (H.Blocks l I)) (dst : ℕ) :
    receipt name dst L * receipt name (dst+2*k) R ≤ pairReceipt name dst (DoublePacking.combine I L R) := by
  have h : receipt name dst L * receipt name (dst+2*k) R ≤ junk :=
    discard (Flat.mul (receipt_flat name dst L) (receipt_flat name (dst+2*k) R))
  cases L <;> cases R <;> first | exact h | exact le_rfl

include X in
theorem restricted_input (I : Finset (Fin m))
    (S : CentroidRoots.Source (Child.graph G I) N) (x : ℕ) :
    Child.ready G I name x ≤ waiting (restricted hn I S) name m x := by
  have hi : I.card ≤ m := I.card_le_univ.trans_eq (by simp)
  have hm : m+m ≤ N := by simpa [Fintype.card_sum] using hn
  exact Child.ready_source _ _ X.loopless (by omega : I.card ≤ N) _ _

include X Y in
theorem pair_packets (I : Finset (Fin m))
    (S : CentroidRoots.Source (Child.graph G I) N)
    (T : CentroidRoots.Source (Child.graph H I) N) (out : ℕ) :
    Child.both G H I I name out ≤
      packets (restricted hn I S) (restricted hn I T) name name m out :=
  Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (restricted_input X hn name I S _))
    (restricted_input Y hn name I T _)

def pairUnits (N m k l : ℕ) := 2*(Nat.clog 2 N)*m+2*(k+l)

theorem pair_time {c : ℕ} (h : c ≤ m) (s t u : ℝ≥0∞) :
    s + ((t+C.scale*(units (Nat.clog 2 N) c k:ℝ≥0∞)) +
      (u+C.scale*(units (Nat.clog 2 N) c l:ℝ≥0∞))+79+80) ≤
      s+(t+u)+C.scale*(pairUnits N m k l:ℝ≥0∞)+160 := by
  have hh : units (Nat.clog 2 N) c k + units (Nat.clog 2 N) c l ≤ pairUnits N m k l := by
    have := Nat.mul_le_mul_left (Nat.clog 2 N) h
    unfold pairUnits units
    rw [Nat.mul_assoc]
    omega
  have h' := mul_le_mul_right (Nat.cast_le.mpr hh) C.scale
  rw [Nat.cast_add,mul_add] at h'
  calc
    _ = s+(t+u)+(C.scale*(units (Nat.clog 2 N) c k:ℝ≥0∞)+
        C.scale*(units (Nat.clog 2 N) c l:ℝ≥0∞)) + (79+80) := by ac_rfl
    _ ≤ _ := add_le_add (add_le_add_right h' _) (by norm_num)

end GraphicMI.Ram.Fresh.Driver.Machine
