module

public import GraphicMI.Ram.FreshRecursion

/-! # Root-level verifier for a weighted packing trial -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph Adaptive
open scoped ENNReal

set_option maxHeartbeats 2700000
set_option maxRecDepth 3200

variable {V E : Type*} {G : LGraph V E} {N b A k q : ℕ}
    (C : Machine N b A) (D : Local G N) (name : E → ℕ)
    (hk : 2 ≤ k) (hu : k ≤ N) (a : E → ℤ)
    {σ : Bits} {z : Option (G.Packed k)}

noncomputable def packReceipt (dst : ℕ) : Option (G.Packed k) → Assn
  | none => junk
  | some B => receipt name dst (some B.blocks)

variable [DecidableEq E]

theorem pack_combine {S : Finset E} (Z : G.SplitAnswer S k a)
    (L : Option (G.Blocks (k/2) Z.left)) (R : Option (G.Blocks (k-k/2) Z.right)) (dst : ℕ) :
    receipt name dst L * receipt name (dst+2*(k/2)) R ≤
      packReceipt name dst ((Z.join L R).map (fun B => ⟨Z.left ∪ Z.right,B⟩)) := by
  have h : receipt name dst L * receipt name (dst+2*(k/2)) R ≤ junk :=
    discard (Flat.mul (receipt_flat name dst L) (receipt_flat name (dst+2*(k/2)) R))
  cases L with
  | none => exact h
  | some l =>
    cases R with
    | none => exact h
    | some r =>
      exact le_of_eq (combine name dst l r Z.disjoint (by omega : k/2+(k-k/2)=k) rfl)

noncomputable def packTree :=
  Fresh.pack C.Q C.c (fixed G N b A) () D hk hu a (Nat.clog 2 k-1)

theorem verify_split (hname : ∀ i, name i < C.M)
    (he : read (C.s.sampler A) (C.packTree D hk hu a) σ = some (q,z)) :
    ∃ (q₀ q₁ : ℕ) (τ : Tape b A (D.ticket hk hu)) (T : ℝ≥0∞),
      (C.s.sampler A (D.ticket hk hu)).read σ = some (q₀,τ) ∧ q = q₀+q₁ ∧
      C.s.bill A (D.ticket hk hu) σ + C.T*((D.m+1:ℕ):ℝ≥0∞) + T + 100 ≤
        C.charge (C.packTree D hk hu a) σ + C.scale*(units (Nat.clog 2 k) D.m k:ℝ≥0∞) ∧
      ∀ {j out base ans dst : ℕ}, out+Child.bothSpace D.m < 2^C.w → dst+2*k < 2^C.w →
        base ≤ frontier N C.D j → j+C.fuel (k/2)+C.fuel (k-k/2) ≤ C.J →
        let I := D.result C.Q C.c hk hu a τ
        Call C.w C.p (C.f+1) [C.env,0,D.m,k/2,k-k/2,out,base,ans,dst] (skipBits q₀ σ) q₁ T
          (C.P * Child.both D.graph D.graph I.toLeft I.toRight (name ∘ D.ix) out *
            tail C.w base * (ans ↦ 0) * Assn.free dst (2*k))
          (· ≤ frontier N C.D (j+C.fuel (k/2)+C.fuel (k-k/2)))
          (result C.w C.P ans (Child.status z) (packReceipt name dst z)) := by
  unfold packTree Fresh.pack Fresh.split at he
  obtain ⟨a₀,τ,s,ha,hf,rfl⟩ := (ask_iff _).mp he
  obtain ⟨u,L,v,R,hl,hr,rfl,rfl⟩ := fork_iff.mp hf
  let I := D.result C.Q C.c hk hu a τ
  let Z := D.answer C.Q C.c hk hu a τ
  let X := Classical.choice (D.hasSource I.toLeft)
  let Y := Classical.choice (D.hasSource I.toRight)
  let DL := D.child I.toLeft X
  let DR := D.child I.toRight Y
  let d := Nat.clog 2 k-1
  have hd : d+1 = Nat.clog 2 k := Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)
  have hd' : k ≤ 2^d*2 := by rw [←pow_succ,hd]; exact Nat.le_pow_clog (by decide) k
  have hm : I.toLeft.card+I.toRight.card ≤ D.m := by
    have h : Z.left.card + Z.right.card ≤ D.edges.card := by
      rw [←Finset.card_union_of_disjoint Z.disjoint]
      exact Finset.card_le_card Z.inside
    change (I.toLeft.map D.ix).card+(I.toRight.map D.ix).card ≤ _ at h
    simpa only [Finset.card_map,D.edges_card] using h
  have hL : C.Realizes DL name d (k/2) := C.realizes DL name hname (by omega) (by omega) (by omega)
  have hR : C.Realizes DR name d (k-k/2) := C.realizes DR name hname (by omega) (by omega) (by omega)
  let U := C.charge (C.subtree DL d (k/2)) (skipBits a₀ σ) + C.scale*(units d DL.m (k/2):ℝ≥0∞)
  let V := C.charge (C.subtree DR d (k-k/2)) (skipBits u (skipBits a₀ σ)) +
    C.scale*(units d DR.m (k-k/2):ℝ≥0∞)
  let join := fun L R => (Z.join L R).map (fun B => (⟨Z.left ∪ Z.right,B⟩ : G.Packed k))
  refine ⟨a₀,u+v,τ,U+V+79+80,ha,rfl,?_,?_⟩
  · unfold packTree Fresh.pack Fresh.split charge
    rw [sample_ask _ ha]
    erw [sample_fork (join := join) (C.s.bill A) hl hr]
    rw [←hd]
    exact C.combine_time hk hm _ _ _
  intro j out base ans dst ho hout hb hj
  have hkl : k/2+(k-k/2)=k := by omega
  have hy : Child.status (join L R) =
      Child.verdict 0 D.m I.toLeft.card I.toRight.card (Child.status L) (Child.status R) := by
    cases L <;> cases R <;> rfl
  have hc := fun {st args hf ω} (r : ℕ) =>
    C.delegate (ans := ans) D name I.toLeft I.toRight X Y L R _ _ (by simp)
      ho (dst := dst) (by rwa [hkl]) hb hj (hL hl) (hR hr) hy (pack_combine name a Z L R dst)
      (st := st) (args := args) (hf := hf) (ω := ω) r
  rw [hkl] at hc
  exact @hc

end GraphicMI.Ram.Fresh.Driver.Machine
