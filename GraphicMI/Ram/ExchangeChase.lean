module

public import GraphicMI.Ram.EulerLists
public import GraphicMI.DecodeExchange
public import WordRAM.Std.Array

/-!
# Finding the output edge of a selected gate path

Parent pointers use zero for a missing parent and one plus the local
gate index otherwise. The time bound counts only the gates inspected.
-/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Sep Gates Euler

variable {V E D O : Type*} {G : LGraph V E} {N : Gates E O D} {m d w : ℕ}
  (idx : E ≃ Fin m) (gd : D ≃ Fin d) (H : N.Realization G)
  (f : Arc E O D → ℕ)

def ptr : Option D → ℕ
  | none => 0
  | some x => (gd x).val+1

def exitFlow (g : D) := f (.inr (.inr (g,false)))

def parent (N : Gates E O D) := table gd (fun g => ptr gd (N.up g))

def labels := table gd (fun g => (idx (H.label g)).val)

theorem chase_length (N : Gates E O D) (n : ℕ) (g : D) :
    (N.chase f n g).2 ≤ n := by
  induction n generalizing g with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [chase]
    split
    · exact Nat.le_succ n
    · cases N.up g with
      | none => exact Nat.le_succ n
      | some p => exact (ih p).trans (Nat.le_succ _)

wram_def follow (flow,up,out,fuel,x) {
  while fuel {
    fuel := fuel-1
    if mem[flow+x] {
      return mem[out+x]
    }
    p := mem[up+x]
    if p == 0 {
      return mem[out+x]
    }
    x := p-1
  }
  return mem[out+x]
}

def followSpec : Spec (ℕ × D) where
  pre := fun (n,g) args => ⨆ (flow : ℕ) (up : ℕ) (out : ℕ),
    ⌜args = [flow,up,out,n,(gd g).val]⌝ *
      Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
      Assn.list out (labels idx gd H)
  post := fun (n,g) args r => ⨆ (flow : ℕ) (up : ℕ) (out : ℕ),
    ⌜args = [flow,up,out,n,(gd g).val] ∧ r = (idx (H.label (N.chase f n g).1)).val⌝ *
      Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
      Assn.list out (labels idx gd H)

set_option maxHeartbeats 1400000 in
theorem follow_meets {p : Program} {j : ℕ} (hp : p.procs[j]? = some follow) (hw : 1 < 2^w) :
    Meets w p j ((followSpec idx gd H f).withCost fun t _ =>
      50*(t.1-(N.chase f t.1 t.2).2)+20) := by
  have hf := table_length gd (exitFlow f)
  have hu : (parent gd N).length = d := table_length _ _
  have ho : (labels idx gd H).length = d := table_length _ _
  sep_enter ⟨n,g⟩
  have hc := chase_length f N n g
  sep_while (fun q : ℕ × D × ℕ =>
    (⟨[flow,up,out,q.1,(gd q.2.1).val,q.2.2],N.chase f n g = N.chase f q.1 q.2.1 ∧
      (N.chase f n g).2 ≤ q.1,50*(q.1-(N.chase f n g).2)+15,
      [Assn.list flow (table gd (exitFlow f)),Assn.list up (parent gd N),
       Assn.list out (labels idx gd H)]⟩ : SInv))
    (fun q => q.1) from (n,g,0) with ⟨k,z,t⟩
  · have hx : (table gd (exitFlow f))[(gd z).val]'(by simp) = f (.inr (.inr (z,false))) :=
      table_get _ _ _
    have hy : (parent gd N)[(gd z).val]'(by omega) = ptr gd (N.up z) := table_get _ _ _
    have hz : (labels idx gd H)[(gd z).val]'(by omega) = (idx (H.label z)).val :=
      table_get _ _ _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcond
    rw [chase] at hinv
    iterate 2 sep_step
    · rw [ite_eq_left (by omega)] at hinv
      have hc' : (N.chase f n g).2 = k := congrArg Prod.snd hinv
      sep_run
    · rw [ite_eq_right (by omega)] at hinv
      iterate 3 sep_step
      · have he : N.up z = none := by
          cases h : N.up z with
          | none => rfl
          | some y => rw [h,ptr] at hy; omega
        rw [he] at hinv
        have hc' : (N.chase f n g).2 = k := congrArg Prod.snd hinv
        sep_run
      · obtain ⟨y,hy'⟩ := Option.ne_none_iff_exists'.mp (show N.up z ≠ none by
          intro he; rw [he,ptr] at hy; omega)
        rw [hy'] at hinv
        rw [hy',ptr] at hy
        have hb : (N.chase f n g).2 ≤ k := by rw [hinv]; exact chase_length f N k y
        sep_run
        sep_exists (k,y,(gd y).val+1)
  · have hz : (labels idx gd H)[(gd z).val]'(by omega) = (idx (H.label z)).val :=
      table_get _ _ _
    rw [chase] at hinv
    sep_run

end GraphicMI.Ram.Exchange
