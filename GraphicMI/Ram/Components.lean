module

public import GraphicMI.Ram.Greedy
public import WordRAM.Std.UnionFind
public import WordRAM.Std.ListFacts

/-! The union-find partition after scanning the first i labels is
exactly reachability using those labels. -/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM

variable {n m : ℕ} {G : LGraph (Fin n) (Fin m)} {S S' : ℕ → ℕ} {r : ℕ}

def Components (G : LGraph (Fin n) (Fin m)) (i : ℕ) (S : ℕ → ℕ) :=
  ∀ x y : Fin n, S x = S y ↔ G.Joined (earlier i) x y

theorem components_init (G : LGraph (Fin n) (Fin m)) : Components G 0 id := by
  intro x y
  constructor
  · intro h
    obtain rfl : x = y := Fin.ext h
    exact .refl _
  · intro h
    have eq := G.joined_iff.mp h (fun z => decide (x = z)) (by simp)
    have : x = y := by simpa using eq
    rw [this]

variable {i : ℕ}

theorem Components.test (h : Components G i S) (hi : i < m) :
    S (G.src ⟨i, hi⟩) = S (G.dst ⟨i, hi⟩) ↔ G.Spans (earlier i) ⟨i, hi⟩ :=
  (h _ _).trans (G.spans_iff _ _).symm

theorem Components.merge (h : Components G i S) (hi : i < m)
    (hu : WordRAM.Std.IsUnion n S (G.src ⟨i, hi⟩) (G.dst ⟨i, hi⟩) r S') :
    Components G (i + 1) S' := by
  let e : Fin m := ⟨i, hi⟩
  let u := G.src e
  let v := G.dst e
  have link : G.Joined (earlier (i + 1)) u v := .edge e (earlier_mem.mpr (Nat.lt_succ_self _))
  have old (x y : Fin n) (he : S x = S y) : G.Joined (earlier (i + 1)) x y := by
    apply G.joined_iff.mpr
    intro c hc
    exact G.joined_iff.mp ((h x y).mp he) c fun j hj =>
      hc j (earlier_mem.mpr ((earlier_mem.mp hj).trans (Nat.lt_succ_self _)))
  have same (x : Fin n) (hx : S x = S u ∨ S x = S v) :
      G.Joined (earlier (i + 1)) x v :=
    hx.elim (fun hxu => (old _ _ hxu).trans link) (old _ _)
  have eq (x : Fin n) : S' x = if S x = S u ∨ S x = S v then r else S x := hu.2 _ x.isLt
  intro x y
  constructor
  · rw [eq x, eq y]
    split_ifs with hx hy hy <;> intro he
    · exact (same _ hx).trans (same _ hy).symm
    · exact (hy (by rw [← he]; exact hu.1)).elim
    · exact (hx (by rw [he]; exact hu.1)).elim
    · exact old _ _ he
  · intro hj
    induction hj with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
    | edge j hj =>
      rw [show earlier (i + 1) = insert e (earlier i) from earlier_succ e] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change S' u = S' v
        simp [eq]
      · have hs := (h _ _).mpr (.edge j hj)
        rw [eq, eq, hs]

theorem Components.skip (h : Components G i S) (hi : i < m)
    (he : S (G.src ⟨i, hi⟩) = S (G.dst ⟨i, hi⟩)) : Components G (i + 1) S := by
  apply h.merge (r := S (G.src ⟨i, hi⟩)) hi
  refine ⟨Or.inl rfl, ?_⟩
  intro z _
  simp only [← he, or_self]
  split <;> first | assumption | rfl

theorem Components.skip_step (h : Components G i S) (hi : i < m)
    (he : S (G.src ⟨i, hi⟩) = S (G.dst ⟨i, hi⟩)) :
    (selected G (i + 1)).card = (selected G i).card ∧
      (flags G)[i]'(by simpa using hi) = 0 := by
  have hs := (h.test hi).mp he
  exact ⟨congrArg Finset.card (selected_skip G ⟨i, hi⟩ hs), by simp [flags, hs]⟩

theorem Components.take_step (h : Components G i S) (hi : i < m)
    (he : S (G.src ⟨i, hi⟩) ≠ S (G.dst ⟨i, hi⟩)) :
    (selected G (i + 1)).card = (selected G i).card + 1 ∧
      (flags G)[i]'(by simpa using hi) = 1 := by
  have hs := mt (h.test hi).mpr he
  exact ⟨selected_succ_card G ⟨i, hi⟩ hs, by simp [flags, hs, hi]⟩

open WordRAM.Sep

noncomputable def state (G : LGraph (Fin n) (Fin m)) (i a : ℕ) : Assn :=
  ⨆ S : ℕ → ℕ, ⌜Components G i S⌝ * Assn.uf a n S

theorem state_eq (G : LGraph (Fin n) (Fin m)) (i a : ℕ) :
    state G i a = ⨆ S : ℕ → ℕ, ⌜Components G i S⌝ * Assn.uf a n S := rfl

theorem state_intro {a : ℕ} (h : Components G i S) :
    Assn.uf a n S ≤ state G i a * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of S le_rfl)
  rw [Assn.pure_of_holds h, one_mul]

instance {a : ℕ} : Affine (state G i a) :=
  ⟨Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_uf _ _ _)⟩

end GraphicMI.Ram
