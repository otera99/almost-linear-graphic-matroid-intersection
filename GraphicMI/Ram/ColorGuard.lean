module

public import GraphicMI.Ram.ColorPublisher

/-! Check the status word before reading any forest descriptors. -/

@[expose] public section

namespace GraphicMI.Ram.ColorPublisher

open WordRAM WordRAM.Sep LGraph Fresh.Driver

variable {m k w f : ℕ} {V : Type*} {G : LGraph V (Fin m)} {S : Finset (Fin m)}
    (z : Option (G.Blocks k S)) {p : Program}

def field : List ℕ :=
  match z with
  | none => List.replicate m 0
  | some B => colors B

@[simp] theorem field_length : (field z).length = m := by cases z <;> simp [field]

wram_def guard (publishP : ℕ) (k,dst,base,ans) {
  a := mem[ans]
  mem[base] := a
  if a {
    r := publishP(k,dst,base+1)
  }
  return 0
}

def guardCode (f : ℕ) := [guard (f+1)] ++ code (f+1)

def guardSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (dst : ℕ) (base : ℕ) (ans : ℕ),
    ⌜args = [k,dst,base,ans] ∧ dst+2*k < 2^w ∧ base+1 < 2^w⌝ *
    receipt Fin.val dst z * (ans ↦ Child.status z) * Assn.free base (m+1)
  post _ args v := ⨆ (dst : ℕ) (base : ℕ) (ans : ℕ),
    ⌜args = [k,dst,base,ans] ∧ v = 0⌝ * (ans ↦ Child.status z) *
      (base ↦ Child.status z) * Assn.list (base+1) (field z)

set_option maxHeartbeats 1100000 in
theorem guard_meets (hw : 2 < 2^w) (hp : p.HasAt f (guardCode f)) :
    Meets w p f ((guardSpec z w).withCost fun _ _ => 100*(m+k)+160) := by
  have h0 : p.procs[f]? = some (guard (f+1)) := hp.head
  cases z with
  | none =>
    sep_enter
    sep_apply Assn.free_succ base m
    have hb : Child.status (none : Option (G.Blocks k S)) = 0 := rfl
    sep_step
    subst a
    sep_step
    sep_step
    sep_run
    rw [← mul_assoc,mul_comm]
    refine Assn.mul_le_mul_of_le le_rfl ((Assn.noDebt_credits (by omega)).mul ?_)
    exact fun _ _ hc => le_of_eq (receipt_flat _ _ _ hc).symm
  | some B =>
    have h1 := publish_meets B hw (show p.HasAt (f+1) (code (f+1)) from tail_at hp)
    sep_enter
    sep_apply Assn.free_succ base m
    have he : receipt Fin.val dst (some B) = Fresh.Driver.records Fin.val dst (List.ofFn B.assign) := rfl
    sep_apply he
    have hb : Child.status (some B) = 1 := rfl
    sep_step
    subst a
    sep_step
    sep_step
    · sep_step from ()
      sep_run

end GraphicMI.Ram.ColorPublisher
