module

public import GraphicMI.Ram.FreshPairRoot

/-! # Root-level verifier for a scaled pair trial -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph Adaptive
open scoped ENNReal

set_option maxHeartbeats 2700000
set_option maxRecDepth 3200

variable {N b A k l n m r j out base ans dst q : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (C : Machine N b A) (X : CentroidRoots.Source G N) (Y : CentroidRoots.Source H N)
    (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N) (name : Fin m → ℕ)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N) (a : Fin m → ℤ)
    {σ : Bits} {z : Option (G.DoublePacking H k l)}

noncomputable def pairTree :=
  Fresh.pair X Y hn C.Q C.c (fixed G N b A) (fixed H N b A) () () hk hl uk ul a

theorem verify_pair (hname : ∀ i, name i < C.M)
    (he : read (C.s.sampler A) (C.pairTree X Y hn hk hl uk ul a) σ = some (q,z)) :
    ∃ (q₀ q₁ : ℕ) (τ : Tape b A (pairTicket m hk hl uk ul)) (T : ℝ≥0∞),
      (C.s.sampler A (pairTicket m hk hl uk ul)).read σ = some (q₀,τ) ∧
      q = q₀+q₁ ∧
      C.s.bill A (pairTicket m hk hl uk ul) σ + T ≤
        C.charge (C.pairTree X Y hn hk hl uk ul a) σ + C.scale*(pairUnits N m k l:ℝ≥0∞)+160 ∧
      ∀ {j out base ans dst : ℕ}, out+Child.bothSpace m < 2^C.w → dst+2*(k+l) < 2^C.w →
        base ≤ frontier N C.D j → j+C.fuel k+C.fuel l ≤ C.J →
        let I := ScaledPlan.run (X.pairPlan Y C.Q C.c hk hl) a b A τ
        Call C.w C.p (C.f+1) [C.env,0,m,k,l,out,base,ans,dst] (skipBits q₀ σ) q₁ T
          (C.P * Child.both G H I I name out * tail C.w base * (ans ↦ 0) * Assn.free dst (2*(k+l)))
          (· ≤ frontier N C.D (j+C.fuel k+C.fuel l))
          (result C.w C.P ans (Child.status z) (pairReceipt name dst z)) := by
  unfold pairTree Fresh.pair at he
  obtain ⟨a₀,τ,s,ha,hf,rfl⟩ := (ask_iff _).mp he
  obtain ⟨u,L,v,R,hl',hr',rfl,rfl⟩ := fork_iff.mp hf
  let I := ScaledPlan.run (X.pairPlan Y C.Q C.c hk hl) a b A τ
  let DX := Classical.choice ((initial X hn).hasSource I)
  let DY := Classical.choice ((initial Y hn).hasSource I)
  let DL := restricted hn I DX
  let DR := restricted hn I DY
  let d := Nat.clog 2 N
  have hi : I.card ≤ m := I.card_le_univ.trans_eq (by simp)
  have hL : C.Realizes DL name d k := C.realizes DL name hname hk uk
    (uk.trans (Nat.le_pow_clog (by decide) N))
  have hR : C.Realizes DR name d l := C.realizes DR name hname hl ul
    (ul.trans (Nat.le_pow_clog (by decide) N))
  let U := C.charge (C.subtree DL d k) (skipBits a₀ σ) + C.scale*(units d I.card k:ℝ≥0∞)
  let V := C.charge (C.subtree DR d l) (skipBits u (skipBits a₀ σ)) + C.scale*(units d I.card l:ℝ≥0∞)
  refine ⟨a₀,u+v,τ,U+V+79+80,ha,rfl,?_,?_⟩
  · unfold pairTree Fresh.pair charge
    rw [sample_ask _ ha]
    erw [sample_fork (join := DoublePacking.combine I) (C.s.bill A) hl' hr']
    exact C.pair_time hi _ _ _
  intro j out base ans dst ho hd hb hj I₀ st args hf ω y hw hv hoo hσ
  have hm : m ≤ N := by simpa using X.size
  have hz : Child.status (DoublePacking.combine I L R) =
      Child.verdict 0 m DL.m DR.m (Child.status L) (Child.status R) := by
    cases L <;> cases R <;> rfl
  rw [hz]
  refine Call.conseq
    (C.inspect (ans := ans) (mode := 0) DL DR name name hm hi hi (by simp) ho hd hb hj (hL hl') (hR hr'))
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le le_rfl (pair_packets X Y hn name I DX DY out)) le_rfl) le_rfl) le_rfl)
    le_rfl ?_ y hw hv hoo hσ
  exact fun _ h => ⟨h,Assn.mul_le_mul_of_le le_rfl (pair_combine name I L R dst)⟩

end GraphicMI.Ram.Fresh.Driver.Machine
