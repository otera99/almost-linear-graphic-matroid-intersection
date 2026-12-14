module

public import GraphicMI.Ram.FreshMachine

/-! Verify both children delivered by a parent RAM call. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph
open scoped ENNReal

variable {V W E F : Type*} {G : LGraph V E} {H : LGraph W F}
    {N b A k l m j out base ans dst mode q r : ℕ}
    (C : Machine N b A) (D : Local G N) (R : Local H N) (name : E → ℕ) (label : F → ℕ)
    {σ : Bits} {L : Option (G.Blocks k D.edges)} {K : Option (H.Blocks l R.edges)}
    {T U : ℝ≥0∞}

noncomputable def packets (m out : ℕ) :=
  header out D.n R.n * waiting D name m (out+2) * waiting R label m (second out m)

theorem address (ho : out+Child.bothSpace m < 2^C.w) :
    out+2+Child.space m < 2^C.w ∧ second out m+Child.space m < 2^C.w := by
  unfold Child.bothSpace at ho
  unfold second
  omega

set_option maxHeartbeats 1500000 in
theorem inspect (hm : m ≤ N) (h₁ : D.m ≤ m) (h₂ : R.m ≤ m)
    (hc : mode ≠ 0 → D.m+R.m ≤ m)
    (ho : out+Child.bothSpace m < 2^C.w) (hd : dst+2*(k+l) < 2^C.w)
    (hb : base ≤ frontier N C.D j) (hj : j+C.fuel k+C.fuel l ≤ C.J)
    (hL : C.Serves D name k σ q T L)
    (hR : C.Serves R label l (skipBits q σ) r U K) :
    Call C.w C.p (C.f+1) [C.env,mode,m,k,l,out,base,ans,dst] σ (q+r) (T+U+79+80)
      (C.P * packets D R name label m out * tail C.w base * (ans ↦ 0) * Assn.free dst (2*(k+l)))
      (· ≤ frontier N C.D (j+C.fuel k+C.fuel l))
      (result C.w C.P ans (Child.verdict mode m D.m R.m (Child.status L) (Child.status K))
        (receipt name dst L * receipt label (dst+2*k) K)) := by
  let L' := waiting D name m (out+2)
  let R' := waiting R label m (second out m)
  have he : C.P * packets D R name label m out * tail C.w base * (ans ↦ 0) * Assn.free dst (2*(k+l)) =
      work C.w C.P L' R' base ans dst k l * header out D.n R.n := by
    unfold packets work L' R'
    ac_rfl
  rw [he]
  have hv : C.p.procs[C.f+1]? = some (verify (C.f+2)) := C.instructions 1 (by simp [code])
  have hw : C.p.procs[C.f+2]? = some (worker C.f (C.f+4)) := C.instructions 2 (by simp [code])
  have hp : C.p.procs[C.f+4]? = some putNode := C.instructions 4 (by simp [code])
  have hx := C.address ho
  apply verify_call hv C.width ho (by omega) (waiting_has _ _ _ _) (waiting_has _ _ _ _)
  exact worker_call hw hp ((by decide : 1 < 18).trans C.width) C.flat
    (waiting_flat _ _ _ _) (waiting_flat _ _ _ _) (Child.status_le _) (Child.status_le _) hc
    (hL h₁ hm hx.1 (by omega) hb (by omega))
    (fun _ h => hR h₂ hm hx.2 (by omega) h hj)

theorem ready (I : Finset (Fin D.m)) (X : Source (Child.graph D.graph I) N) (x : ℕ) :
    Child.ready D.graph I (name ∘ D.ix) x ≤ waiting (D.child I X) name D.m x := by
  have h : I.card ≤ D.m := I.card_le_univ.trans_eq (by simp)
  have := D.span
  exact Child.ready_source _ _ D.source.loopless (by omega : I.card ≤ N) _ _

theorem children (I J : Finset (Fin D.m)) (X : Source (Child.graph D.graph I) N)
    (Y : Source (Child.graph D.graph J) N) (out : ℕ) :
    Child.both D.graph D.graph I J (name ∘ D.ix) out ≤
      packets (D.child I X) (D.child J Y) name name D.m out :=
  Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (ready D name I X _)) (ready D name J Y _)

end GraphicMI.Ram.Fresh.Driver.Machine
