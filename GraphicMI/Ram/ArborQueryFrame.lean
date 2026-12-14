module

public import GraphicMI.Ram.ArborQuick

/-! Reserve the output cells before calling a packing procedure. Both
the input graph and its one-forest mask stay live for later queries. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Fresh.Driver Sampling
open ColorPublisher (field)
open scoped ENNReal

variable {m n k w u last : ℕ} {x : PackTrial.Addr} (G : LGraph (Fin n) (Fin m))

theorem start_quick (hx : (inside x m).base < 2^w) :
    beforeQuery G x u w =
      Assn.list u (flags (graph G)) * Assn.free x.base (m+1) *
        (PackTrial.input G (fun _ => 1) x * tail w (inside x m).base) := by
  change x.base+(m+1) < 2^w at hx
  dsimp only [beforeQuery,PackTrial.before,tail,inside]
  rw [show 2^w-x.base=(m+1)+(2^w-(x.base+(m+1))) by omega,Assn.free_add']
  ac_rfl

theorem end_quick (Y : G.Packed k)
    (he : field (PackTrial.assign (some Y)) = column G k) :
    prepared G k u x.base * (PackTrial.input G (fun _ => 1) x * tail w (inside x m).base) =
    afterQuery G x u w (some Y) (inside x m).base := by
  dsimp only [prepared,afterQuery]
  rw [he,show Child.status (some Y) = 1 by rfl]
  ac_rfl

theorem start_deep (hx : (inside x m).base < 2^w) :
    beforeQuery G x u w =
      PackTrial.before G (fun _ => 1) (inside x m) w *
        (Assn.list u (flags (graph G)) * Assn.free x.base (m+1)) := by
  change x.base+(m+1) < 2^w at hx
  dsimp only [beforeQuery,PackTrial.before,tail,inside,PackTrial.input]
  rw [show 2^w-x.base=(m+1)+(2^w-(x.base+(m+1))) by omega,Assn.free_add']
  ac_rfl

theorem pack_flat :
    Flat (PackTrial.before G (fun _ => 1) (inside x m) w) := by
  unfold PackTrial.before PackTrial.input tail
  repeat' first | apply Flat.mul | apply Flat.list

variable (Z : Option (G.Packed k))

theorem after_deep :
    let y := (inside x m).base
    PackTrial.after G (fun _ => 1) (inside x m) w k Z last *
      (Assn.list u (flags (graph G)) * Assn.free x.base (m+1)) =
    (Machine.packReceipt Fin.val (y+1) Z * (y ↦ Child.status Z) * Assn.free x.base (m+1)) *
      (PackTrial.input G (fun _ => 1) x * Assn.list u (flags (graph G)) * tail w last) := by
  dsimp only [PackTrial.after,PackTrial.input,inside]
  ac_rfl

theorem publish_flat :
    let y := (inside x m).base
    Flat (Machine.packReceipt Fin.val (y+1) Z * (y ↦ Child.status Z) * Assn.free x.base (m+1)) := by
  intro y
  rw [PackTrial.as_record]
  exact Flat.mul (Flat.mul (receipt_flat _ _ _) (Flat.cell _ _)) (Flat.free _ _)

theorem query_flat : Flat (afterQuery G x u w Z last) := by
  unfold afterQuery PackTrial.input tail
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list

theorem end_deep :
    ((inside x m).base ↦ Child.status Z) * (x.base ↦ Child.status Z) *
      Assn.list (x.base+1) (field (PackTrial.assign Z)) *
      (PackTrial.input G (fun _ => 1) x * Assn.list u (flags (graph G)) * tail w last) =
    afterQuery G x u w Z last * ((inside x m).base ↦ Child.status Z) := by
  unfold afterQuery
  ac_rfl

theorem deep_time {B : ℝ≥0∞} {T t r : ℕ} (hk : k ≤ m)
    (ht : (t:ℝ≥0∞) ≤ B + ((T+argsSize packArgs:ℕ):ℝ≥0∞))
    (hr : r ≤ argsSize publishArgs + (100*(m+k)+160)+1) :
    ((check.size+(t+(r+2+1)+1)+1:ℕ):ℝ≥0∞)+1 ≤ B + (queryTime m T:ℝ≥0∞) := by
  have h0 : check.size + argsSize packArgs + argsSize publishArgs ≤ 120 := by decide
  have he : check.size+(t+(r+2+1)+1)+1+1 = t+(r+check.size+6) := by omega
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,he,Nat.cast_add]
  refine (add_le_add_left ht _).trans ?_
  rw [add_assoc,← Nat.cast_add]
  exact add_le_add_right (Nat.cast_le.mpr (by unfold queryTime; omega)) _

end GraphicMI.Ram.ArborTrial
