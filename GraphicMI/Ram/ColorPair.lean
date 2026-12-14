module

public import GraphicMI.Ram.ColorGuard
public import GraphicMI.Ram.FreshPairRoot

/-! Publish both partitions using their common original label order.
On rejection, no descriptor is read and both columns stay zero. -/

@[expose] public section

namespace GraphicMI.Ram.ColorPublisher

open WordRAM WordRAM.Sep LGraph Fresh.Driver

variable {m n r k l w f : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (z : Option (G.DoublePacking H k l)) {p : Program}

def pairField : List ℕ :=
  match z with
  | none => List.replicate (m+m) 0
  | some B => colors B.left ++ colors B.right

@[simp] theorem pairField_length : (pairField z).length = m+m := by cases z <;> simp [pairField]

wram_def pair (publishP : ℕ) (m,k,l,dst,base,ans) {
  a := mem[ans]
  mem[base] := a
  if a {
    v := publishP(k,dst,base+1)
    v := publishP(l,dst+2*k,base+1+m)
  }
  return 0
}

def pairCode (f : ℕ) := [pair (f+1)] ++ code (f+1)

noncomputable def pairSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (dst : ℕ) (base : ℕ) (ans : ℕ),
    ⌜args = [m,k,l,dst,base,ans] ∧ dst+2*(k+l) < 2^w ∧ base+1+m < 2^w⌝ *
    Machine.pairReceipt Fin.val dst z * (ans ↦ Child.status z) * Assn.free base (m+m+1)
  post _ args v := ⨆ (dst : ℕ) (base : ℕ) (ans : ℕ),
    ⌜args = [m,k,l,dst,base,ans] ∧ v = 0⌝ * (ans ↦ Child.status z) *
      (base ↦ Child.status z) * Assn.list (base+1) (pairField z)

def pairTime (m k l : ℕ) := 200*(m+k+l)+300

theorem no_rand (f : ℕ) : ∀ s ∈ pairCode f, s.NoRand := by
  intro s hs
  simp only [pairCode,code,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> wram_no_rand

set_option maxHeartbeats 1800000 in
theorem pair_meets (hw : 2 < 2^w) (hp : p.HasAt f (pairCode f)) :
    Meets w p f ((pairSpec z w).withCost fun _ _ => pairTime m k l) := by
  have h0 : p.procs[f]? = some (pair (f+1)) := hp.head
  unfold pairTime
  cases z with
  | none =>
    sep_enter
    sep_apply Assn.free_succ base (m+m)
    have hb : Child.status (none : Option (G.DoublePacking H k l)) = 0 := rfl
    sep_step
    subst a
    sep_step
    sep_step
    sep_run
    rw [← mul_assoc,mul_comm]
    refine Assn.mul_le_mul_of_le le_rfl ((Assn.noDebt_credits (by omega)).mul ?_)
    exact fun _ _ hc => le_of_eq (Eq.symm hc)
  | some B =>
    have h1 := publish_meets B.left hw (show p.HasAt (f+1) (code (f+1)) from tail_at hp)
    sep_enter
    sep_apply Assn.free_succ base (m+m)
    sep_apply Assn.free_add' (base+1) m m
    have he : Machine.pairReceipt Fin.val dst (some B) =
        Fresh.Driver.records Fin.val dst (List.ofFn B.left.assign) *
        Fresh.Driver.records Fin.val (dst+2*k) (List.ofFn B.right.assign) := rfl
    sep_apply he
    have hb : Child.status (some B) = 1 := rfl
    sep_step
    subst a
    sep_step
    sep_step
    · sep_step
      sep_step from ()
      clear h1
      have h2 := publish_meets B.right hw (show p.HasAt (f+1) (code (f+1)) from tail_at hp)
      sep_step from ()
      have he' : Assn.list (base+1) (colors B.left) * Assn.list (base+1+m) (colors B.right) =
          Assn.list (base+1) (pairField (some B)) := by
        rw [pairField,Assn.list_append,colors_length]
      sep_apply he'
      sep_run

end GraphicMI.Ram.ColorPublisher
