/-
The partition invariant uses WordRAM/Std/UnionFind.lean from
https://github.com/mahdi-jfri/WordRam at revision
d9587a3f2aaec7e28160e92cfd52fce0f5764766.
Apache-2.0, see LICENSE-WordRam.
-/
module

public import WordRAM.Std.UnionFind
public import WordRAM.Std.ListFacts

/-!
# Union-find with signed differences

Each non-root stores one extra word U + D(x) - D(parent(x)).
The unknown function D ranges over [0,U]. It is a ghost parameter
of the proof. It appears neither in the program nor in its input.
-/

@[expose] public section

namespace GraphicMI.Ram.Difference
open WordRAM WordRAM.Sep WordRAM.Std

structure Labels where
  U : ℕ
  D : ℕ → ℕ
  le : ∀ x, D x ≤ U

namespace Labels
variable (L : Labels)

def diff (x y : ℕ) := L.U + L.D x - L.D y

@[simp] theorem diff_self (i : ℕ) : L.diff i i = L.U := by simp [diff]

theorem small (x y : ℕ) : L.diff x y ≤ 2*L.U := by
  have := L.le x
  unfold diff
  omega

theorem step (x y z : ℕ) :
    L.diff x y + L.diff y z - L.U = L.diff x z := by
  have := L.le y
  have := L.le z
  unfold diff
  omega

theorem join (x y r s : ℕ) :
    L.diff y x + L.diff x r - L.diff y s = L.diff s r := by
  have := L.le x
  have := L.le r
  have := L.le s
  unfold diff
  omega

theorem reverse (x y : ℕ) : 2*L.U - L.diff x y = L.diff y x := by
  have := L.le x
  have := L.le y
  unfold diff
  omega

end Labels

structure Inv (L : Labels) (n : ℕ) (t q : List ℕ) (S d : ℕ → ℕ) : Prop where
  tree : UFInv n t S d
  length : q.length = n
  edge : ∀ x < n, S x ≠ x → q.getD x 0 = L.diff x (t.getD x 0)

variable {n a b : ℕ} {L : Labels} {t q : List ℕ} {S d : ℕ → ℕ}

theorem Inv.link (h : Inv L n t q S d) {x y : ℕ}
    (hx : x < n) (hy : y < n) (hSx : S x = x) (hSy : S y = y) (hne : x ≠ y)
    (hsz : classSize n S y ≤ classSize n S x) :
    Inv L n ((t.set y x).set (n+x) (classSize n S x + classSize n S y))
      (q.set y (L.diff y x)) (fun z => if S z = y then x else S z)
      (fun z => if S z = y then d z + 1 else d z) := by
  refine ⟨h.tree.link hx hy hSx hSy hne hsz, by simp [h.length], ?_⟩
  intro i hi hroot
  have hl := h.tree.length
  have hq := h.length
  rw [getD_set,getD_set,getD_set]
  simp only [List.length_set,hl,hq]
  by_cases he : i = y
  · subst i
    split_ifs <;> first | rfl | omega
  · have hne' : S i ≠ i := by
      intro hs
      simp [hs,he] at hroot
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.edge i hi hne'

def forest (L : Labels) (n a b : ℕ) (S : ℕ → ℕ) : Assn :=
  ⨆ (t : List ℕ) (q : List ℕ) (d : ℕ → ℕ),
    ⌜Inv L n t q S d⌝ * Assn.list a t * Assn.list b q

theorem forest_eq (L : Labels) (n a b : ℕ) (S : ℕ → ℕ) :
    forest L n a b S = ⨆ (t : List ℕ) (q : List ℕ) (d : ℕ → ℕ),
      ⌜Inv L n t q S d⌝ * Assn.list a t * Assn.list b q := rfl

theorem forest_intro (h : Inv L n t q S d) :
    Assn.list a t * Assn.list b q ≤ forest L n a b S * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of t (Assn.le_iSup_of q (Assn.le_iSup_of d le_rfl)))
  rw [Assn.pure_of_holds h,one_mul]

theorem no_debt (L : Labels) (n a b : ℕ) (S : ℕ → ℕ) : Assn.NoDebt (forest L n a b S) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    ((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance : Affine (forest L n a b S) := ⟨no_debt L n a b S⟩

end GraphicMI.Ram.Difference
