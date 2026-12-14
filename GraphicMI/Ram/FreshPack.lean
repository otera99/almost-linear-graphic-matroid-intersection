module

public import GraphicMI.Ram.FreshSplit

/-!
# Weighted forest packing with fresh calls on compact child presentations

Each request samples the settled graph for this path, invokes the two
children and returns a partition only after both checks. Empty children
are included in the same worst-case count as nonempty ones.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM LGraph Sampling

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {V E κ : Type*} [DecidableEq E] {G : LGraph V E} {N k n b A d w : ℕ}
  (p : Program) (c : ℕ) (F : Choose κ G N b A)

noncomputable def descend : ℕ → Sub κ G N b A
  | 0 => fun _ D k => .ret (SplitOracle.atLeaf G k D.edges)
  | n+1 => fun ctx D k =>
    if h : 2 ≤ k ∧ k ≤ N then
      split p c F (descend n) ctx D h.1 h.2 (fun _ => 1) SplitOracle.assemble
    else .ret (SplitOracle.atLeaf G k D.edges)

variable (ctx : κ) (D : Local G N)

theorem descend_bound (n k : ℕ) :
    Bound size (descend p c F n ctx D k) (n*D.m+(k-1)) := by
  induction n generalizing ctx D k with
  | zero => exact .ret _ _
  | succ n ih =>
    simp only [descend]
    split
    · exact split_bound _ _ _ _ _ _ _ _ _ _ ih
    · exact .ret _ _

variable (P : Adaptive.Source (Tape (N := N) b A))

theorem descend_bad (hn : 0 < N) (hA : 1 ≤ A)
    (hk : 1 ≤ k) (hu : k ≤ N) (hd : k ≤ 2^n) (h : G.Packing k D.edges) :
    Bad P (N^b) (k-1) (descend p c F n ctx D k) (· = none) := by
  induction n generalizing ctx D k with
  | zero =>
    rw [pow_zero] at hd
    exact never P (SplitOracle.atLeaf_ok (by omega) h)
  | succ n ih =>
    simp only [descend]
    split
    next hk' =>
      apply split_bad p c F _ ctx D hk'.1 hk'.2 _ _ P hn
        (fun _ => by exact_mod_cast hA) hd (fun i e _ => ih i e)
      intro Z L R hL hR hj
      exact ((SplitOracle.assemble_none Z (Z.full h) L R).mp hj).elim hL hR
    next hk' => exact never P (SplitOracle.atLeaf_ok (by omega) h)

variable (hk : 2 ≤ k) (hu : k ≤ N) (a : E → ℤ)

noncomputable def pack (n : ℕ) : Tree (Tape (N := N) b A) (Option (G.Packed k)) :=
  split p c F (descend p c F n) ctx D hk hu a fun Z L R =>
    (Z.join L R).map fun B => ⟨Z.left ∪ Z.right,B⟩

theorem pack_bound (n : ℕ) :
    Bound size (pack p c F ctx D hk hu a n) ((n+1)*D.m+(k-1)) :=
  split_bound _ _ _ _ _ _ _ _ _ _ (fun i e => descend_bound p c F i e n)

theorem pack_bad (hn : 0 < N) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) (hd : k ≤ 2^(n+1)) :
    Bad P (N^b) (k-1) (pack p c F ctx D hk hu a n) (· = none) := by
  apply split_bad p c F _ ctx D hk hu a _ P hn ha hd
    (fun i e _ => descend_bad p c F i e P hn hA)
  intro Z L R hL hR hj
  exact ((Z.join_none L R).mp (Option.map_eq_none_iff.mp hj)).elim hL hR

variable [Fintype E]

theorem pack_all (n : ℕ) (hD : D.edges = Finset.univ) :
    All (fun x => ∀ y, x = some y → Packed.Optimal a y) (pack p c F ctx D hk hu a n) := by
  apply split_all
  intro Z L R y he
  obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp he
  exact fun I hI => Z.dominates I (hD.symm ▸ Finset.subset_univ I) hI

theorem pack_estimate (F : Choose κ G N (b+1) A) (s : Settings N (b+1) d w)
    (hD : D.edges = Finset.univ) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) (hb : 0 < b) :
    let n := Nat.clog 2 k - 1
    let t := pack p c F ctx D hk hu a n
    let P := s.sampler A
    let C := sampling P (s.bill A) t
    Estimate (attempt P t) (Packed.Optimal a) C
      ((rounds N (b+1) A+2)*((n+1)*D.m+(k-1))) (N^b) := by
  have hd : k ≤ 2^(Nat.clog 2 k-1+1) := by
    rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)]
    exact Nat.le_pow_clog (by decide) _
  exact Fresh.estimate _ _ (pack_all _ _ _ _ _ _ _ _ _ hD)
    (pack_bad p c F ctx D (s.sampler A) hk hu a (by omega) hA ha hd)
    (by omega) s.big hb (s.work (pack_bound _ _ _ _ _ _ _ _ _))

end GraphicMI.Ram.Fresh
