/-
Comparison-oracle adaptation of WordRAM/Std/Sort.lean from
https://github.com/mahdi-jfri/WordRam at revision
d9587a3f2aaec7e28160e92cfd52fce0f5764766. Adapted for this project by
replacing native comparisons by oracle calls and proving costs in
the oracle semantics. Apache-2.0, see LICENSE-WordRam.
-/
module

public import WordRAM.Std.Sort
public import WordRAM.Sep.OracleSpec

@[expose] public section

namespace GraphicMI.Ram.Rank
open WordRAM WordRAM.Sep WordRAM.Std

/-- Two one-bit operations. Procedure 5 orders two labels, procedure 6
tests the eligibility of a single label. -/
structure Queries where
  cmp : ℕ → ℕ → Bool
  ok : ℕ → Bool

variable (q : Queries)

def oracle : Oracle Unit where
  call
    | 5 => some fun s args => match args with
      | [i, j] => some ((q.cmp i j).toNat, s)
      | _ => none
    | 6 => some fun s args => match args with
      | [i] => some ((q.ok i).toNat, s)
      | _ => none
    | _ => none

def cmpSpec : OSpec Unit (ℕ × ℕ) :=
  OSpec.ofOraclePure (fun (i, j) args _ => args = [i, j])
    (fun (i, j) _ ds v ds' => v = (q.cmp i j).toNat ∧ ds' = ds)

def okSpec : OSpec Unit ℕ :=
  OSpec.ofOraclePure (fun i args _ => args = [i])
    (fun i _ ds v ds' => v = (q.ok i).toNat ∧ ds' = ds)

variable {w : ℕ} {p : Program}

theorem cmp_meets (hw : 1 < 2 ^ w) : OMeets (oracle q) w p 5 (cmpSpec q) := by
  refine OMeets.of_oracle_pure (O := oracle q) (f := 5) rfl fun ⟨i,j⟩ args ds _ ha => ?_
  subst args
  exact ⟨(q.cmp i j).toNat, ds, rfl, by cases q.cmp i j <;> first | exact hw | exact Nat.two_pow_pos _, rfl, rfl⟩

theorem ok_meets (hw : 1 < 2 ^ w) : OMeets (oracle q) w p 6 (okSpec q) := by
  refine OMeets.of_oracle_pure (O := oracle q) (f := 6) rfl fun i args ds _ ha => ?_
  subst args
  exact ⟨(q.ok i).toNat, ds, rfl, by cases q.ok i <;> first | exact hw | exact Nat.two_pow_pos _, rfl, rfl⟩

wram_def mergeBy (ask : ℕ) (a, n1, b, n2, d) {
  i := 0
  j := 0
  k := 0
  while k < n1 + n2 {
    if i < n1 {
      if j < n2 {
        r := ask(mem[a + i], mem[b + j])
        if r == 1 {
          mem[d + k] := mem[a + i]
          i := i + 1
        } else {
          mem[d + k] := mem[b + j]
          j := j + 1
        }
      } else {
        mem[d + k] := mem[a + i]
        i := i + 1
      }
    } else {
      mem[d + k] := mem[b + j]
      j := j + 1
    }
    k := k + 1
  }
  return 0
}

def mergeBySpec (w : ℕ) : OSpec Unit (List ℕ × List ℕ × List ℕ) where
  pre x args _ := (mergeSpec w).pre x args
  post := fun (xs, ys, _) args ds v ds' => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, xs.length, b, ys.length, d] ∧ v = 0 ∧ ds' = ds⌝ *
      Assn.list a xs * Assn.list b ys * Assn.list d (xs.merge ys q.cmp)

set_option maxHeartbeats 1000000 in
theorem mergeBy_meets (hw : 1 < 2 ^ w) (hp : p.procs[2]? = some (mergeBy 5)) :
    OMeets (oracle q) w p 2 ((mergeBySpec q w).withCost fun x _ =>
      60 * (x.1.length + x.2.1.length + 1)) := by
  have hO : (oracle q).call 2 = none := rfl
  have hcmp := cmp_meets q (p := p) hw
  sep_enter ⟨xs, ys, zs⟩
  let M := xs.merge ys q.cmp
  have hM : M.length = xs.length + ys.length := List.length_merge ..
  sep_run
  sep_while (fun t : ℕ × ℕ × ℕ => (⟨[a, xs.length, b, ys.length, d, t.1, t.2.1,
      t.1 + t.2.1, t.2.2], ds,
      t.1 ≤ xs.length ∧ t.2.1 ≤ ys.length ∧
        M.drop (t.1 + t.2.1) = (xs.drop t.1).merge (ys.drop t.2.1) q.cmp,
      58 * (xs.length + ys.length - (t.1 + t.2.1)) + 8,
      [Assn.list a xs, Assn.list b ys,
        Assn.list d (M.take (t.1 + t.2.1) ++ zs.drop (t.1 + t.2.1))]⟩ : OSInv Unit))
    (fun t => xs.length + ys.length - (t.1 + t.2.1)) from (0, 0, 0) with ⟨i, j, r⟩
  · sep_run
    · exact merge_set_left hinv_2 hcond_1
        (fun _ => Bool.toNat_eq_one.mp (hr_1.symm.trans hcond_3)) (hM.trans h.symm).le
    · exact (merge_step_left hinv_2 hcond_1
        (fun _ => Bool.toNat_eq_one.mp (hr_1.symm.trans hcond_3))).2.2
    · exact merge_set_right hinv_2 hcond_2
        (fun _ h => hcond_3 (hr_1.trans (Bool.toNat_eq_one.mpr h))) (hM.trans h.symm).le
    · exact (merge_step_right hinv_2 hcond_2
        (fun _ h => hcond_3 (hr_1.trans (Bool.toNat_eq_one.mpr h)))).2.2
    · exact merge_set_left hinv_2 hcond_1 (fun _ => by omega) (hM.trans h.symm).le
    · exact (merge_step_left hinv_2 hcond_1 (fun _ => by omega)).2.2
    · exact merge_set_right hinv_2 (by omega) (fun _ => by omega) (hM.trans h.symm).le
    · exact (merge_step_right hinv_2 (by omega) (fun _ => by omega)).2.2
  · sep_run
    exact take_append_drop_eq (by omega) (by omega)

def copyBySpec (w : ℕ) :=
  ((copySpec w).withCost (fun x _ => 17 * (x.1.length + 1))).toOSpec Unit

theorem copyBy_meets (hp : p.procs[3]? = some copy) :
    OMeets (oracle q) w p 3 (copyBySpec w) := by
  have hno : p.NoOracle (oracle q) 3 := by
    intro g hreach
    have he : g = 3 := by
      induction hreach with
      | refl => rfl
      | step _ hp' hdir ih =>
        subst ih
        rw [hp] at hp'
        cases hp'
        simp [copy, forRange, forUp, Stmt.DirectCalls] at hdir
    exact he ▸ (show (oracle q).call 3 = none from rfl)
  exact Meets.toOracle rfl hno ((copy_meets hp).withCost_mono (by intros; omega))

def sortBySpec (w : ℕ) : OSpec Unit (List ℕ × List ℕ) where
  pre x args _ := (msortSpec w).pre x args
  post := fun (xs, _) args ds v ds' => ⨆ (a : ℕ) (t : ℕ) (bs : List ℕ),
    ⌜args = [a, t, xs.length] ∧ v = 0 ∧ bs.length = xs.length ∧ ds' = ds⌝ *
      Assn.list a (xs.mergeSort q.cmp) * Assn.list t bs

set_option maxHeartbeats 1200000 in
theorem sortBy_meets (hw : 1 < 2 ^ w) (hp : p.procs[1]? = some (msort 2 3 1))
    (hm : p.procs[2]? = some (mergeBy 5)) (hc : p.procs[3]? = some copy) :
    OMeets (oracle q) w p 1 ((sortBySpec q w).withCost fun x _ => msortCost 60 17 x.1.length) := by
  have hO : (oracle q).call 1 = none := rfl
  have hmg := mergeBy_meets q hw hm
  have hcp := copyBy_meets q (w := w) hc
  refine omeets_of_below (fun x _ => x.1.length) hO hp fun N hN => ?_
  sep_enter ⟨xs, bs⟩
  have hC := le_msortCost 60 17 xs.length
  sep_step
  · sep_apply congrArg (Assn.list a) (mergeSort_short (le := q.cmp) hcond).symm
    sep_run
  · sep_step
    sep_step
    sep_apply list_split a (xs := xs) (h := m) (by omega)
    sep_apply list_split t (xs := bs) (h := m) (by omega)
    sep_step
    sep_step
    sep_apply list_join t (xs := bs_1) (ys := bs_2) (h := m) (by simp at *; omega)
    sep_step
    sep_apply list_join a (h := m) h_8.symm
    sep_run
    · exact mergeSort_halves xs hm_1
    · have := msortCost_step 60 17 hcond
      simp only [sep_len]
      rw [show min m xs.length = xs.length - xs.length / 2 by omega,
        show xs.length - m = xs.length / 2 by omega, Nat.sub_add_cancel (Nat.div_le_self _ _)]
      omega
    all_goals (simp only [sep_len] at *; wr_omega)

end GraphicMI.Ram.Rank
