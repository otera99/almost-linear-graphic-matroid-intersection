module

public import GraphicMI.Ram.FreshBranch

/-!
# Linking the heap delivered by a split to two recursive calls

This rule works for both the unit objective at an inner node and the
weighted objective at a root. Only the final acceptance test differs.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph
open scoped ENNReal

variable {V E : Type*} {G : LGraph V E} {N b A k l n j out base ans dst mode q r : ℕ}
    (C : Machine N b A) (D : Local G N) (name : E → ℕ)
    {σ : Bits} {T U : ℝ≥0∞}

theorem delegate (I J : Finset (Fin D.m))
    (X : Source (Child.graph D.graph I) N) (Y : Source (Child.graph D.graph J) N)
    (L : Option (G.Blocks k (I.map D.ix))) (R : Option (G.Blocks l (J.map D.ix)))
    (v : ℕ) (cert : Assn)
    (hc : mode ≠ 0 → I.card+J.card ≤ D.m)
    (ho : out+Child.bothSpace D.m < 2^C.w) (hd : dst+2*(k+l) < 2^C.w)
    (hb : base ≤ frontier N C.D j) (hj : j+C.fuel k+C.fuel l ≤ C.J)
    (hL : C.Serves (D.child I X) name k σ q T L)
    (hR : C.Serves (D.child J Y) name l (skipBits q σ) r U R)
    (hv : v = Child.verdict mode D.m I.card J.card (Child.status L) (Child.status R))
    (hz : receipt name dst L * receipt name (dst+2*k) R ≤ cert) :
    Call C.w C.p (C.f+1) [C.env,mode,D.m,k,l,out,base,ans,dst] σ (q+r) (T+U+79+80)
      (C.P * Child.both D.graph D.graph I J (name ∘ D.ix) out *
        tail C.w base * (ans ↦ 0) * Assn.free dst (2*(k+l)))
      (· ≤ frontier N C.D (j+C.fuel k+C.fuel l))
      (result C.w C.P ans v cert) := by
  have hm := D.span
  have hi : I.card ≤ D.m := I.card_le_univ.trans_eq (by simp)
  have hJ : J.card ≤ D.m := J.card_le_univ.trans_eq (by simp)
  rw [hv]
  intro st args hf ω r₀ hw hvv hoo he
  refine Call.conseq (C.inspect (ans := ans) (D.child I X) (D.child J Y) name name (by omega) hi hJ hc ho hd hb hj hL hR)
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le le_rfl (children D name I J X Y out)) le_rfl) le_rfl) le_rfl)
    le_rfl ?_ r₀ hw hvv hoo he
  exact fun _ h => ⟨h,Assn.mul_le_mul_of_le le_rfl hz⟩

theorem combine_time {m x y : ℕ} (hk : 2 ≤ k) (h : x+y ≤ m) (s t u : ℝ≥0∞) :
    s+C.T*((m+1:ℕ):ℝ≥0∞)+
      ((t+C.scale*(units n x (k/2):ℝ≥0∞)) + (u+C.scale*(units n y (k-k/2):ℝ≥0∞))+79+80)+100 ≤
      s+(t+u)+C.scale*(units (n+1) m k:ℝ≥0∞) := by
  have he : m+1 + units n x (k/2) + units n y (k-k/2) ≤ units (n+1) m k := by
    have hh := Nat.mul_le_mul_left n h
    rw [Nat.mul_add] at hh
    unfold units
    rw [Nat.succ_mul n m]
    omega
  have hc : C.T*((m+1:ℕ):ℝ≥0∞)+79+80+100 ≤ C.scale*((m+1:ℕ):ℝ≥0∞) := by
    unfold scale
    rw [add_mul,add_assoc,add_assoc]
    exact add_le_add_right (by
      calc
        _ ≤ (300:ℝ≥0∞) := by norm_num
        _ ≤ _ := le_mul_of_one_le_right (by simp) (by exact_mod_cast (by omega : 1 ≤ m+1))) _
  apply le_trans _ (add_le_add_right (mul_le_mul_right (Nat.cast_le.mpr he) C.scale) (s+(t+u)))
  conv_rhs => rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add]
  apply le_trans _ (add_le_add_right (add_le_add_left (add_le_add_left hc _) _) (s+(t+u)))
  exact le_of_eq (by ac_rfl)

theorem Serves.mono {D : Local G N} {name : E → ℕ} {z : Option (G.Blocks k D.edges)}
    {C : Machine N b A} (h : C.Serves D name k σ q T z) (ht : T ≤ U) :
    C.Serves D name k σ q U z := by
  intro mp x dst base j hm hn hx hd hb hj
  exact Call.conseq (h hm hn hx hd hb hj) le_rfl ht fun _ h => ⟨h,le_rfl⟩

end GraphicMI.Ram.Fresh.Driver.Machine
