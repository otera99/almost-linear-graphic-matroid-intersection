module

public import GraphicMI.Ram.Kruskal
public import GraphicMI.Ram.Weighted

/-! The weighted guarantee of the deterministic program on unsorted
inputs. The output convention retains only positive-weight selected
labels. For integer weights the ordering keys can be computed by
subtracting each positive part from any common upper bound. -/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ)

/-- Index stored in field 1. The fallback is unreachable on valid outputs. -/
def readLabel (out : List ℕ) (i : Fin m) : Fin m :=
  let j := (out.drop 2).getD (i.val * 4 + 1) 0
  if hj : j < m then ⟨j, hj⟩ else i

def readFlags (m : ℕ) (out : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (out.drop (2 + m * 4))[i.val]? = some 1

def readLabels (m : ℕ) (out : List ℕ) : Finset (Fin m) :=
  (readFlags m out).image (readLabel out)

theorem readLabel_output :
    readLabel (m := m) (kruskalOutput H key) = permute key := by
  funext i
  have hidx : i.val * 4 + 1 < (sortedRows H key).flatten.length := by
    rw [rows_flat]; omega
  have hdrop : (kruskalOutput H key).drop 2 =
      (sortedRows H key).flatten ++ flags (reordered H key) := rfl
  have hget : ((kruskalOutput H key).drop 2).getD (i.val * 4 + 1) 0 =
      (permute key i).val := by
    rw [hdrop, List.getD, List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx,
      get_field H key i 1 (by decide)]
    rfl
  simp only [readLabel, hget, Fin.isLt, dite_true, Fin.eta]

theorem readFlags_output :
    readFlags m (kruskalOutput H key) = selected (reordered H key) m := by
  have hdrop : (kruskalOutput H key).drop (2 + m * 4) = flags (reordered H key) := by
    unfold kruskalOutput
    exact List.drop_left' (by rw [List.length_append, rows_flat]; rfl)
  ext i
  simp only [readFlags, hdrop, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getElem?_eq_getElem (show i.val < (flags (reordered H key)).length by simp),
    Option.some.injEq]
  exact flags_at _ i.val i.isLt

theorem readLabels_output {E : Type*} (f : Fin m ↪ E) :
    (readLabels m (kruskalOutput H key)).map f =
      (selected (reordered H key) m).map ((permute key).trans f) := by
  rw [readLabels, readFlags_output, readLabel_output, ← Finset.map_eq_image, Finset.map_map]

variable {V E : Type*} {G : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}

theorem kruskal_real (h : Presents G H v f) (w : E → ℝ)
    (hkey : ∀ i j, key i ≤ key j → 0 < w (f j) → w (f j) ≤ w (f i))
    (hcover : ∀ x, 0 < w x → ∃ i, f i = x)
    {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ out t, RunsTo (wordSize c (kruskalInput H key)) kruskal (kruskalInput H key) ω out t ∧
      t ≤ kruskalBound n m ∧
      let S := ((readLabels m out).map f).filter fun e => 0 < w e
      G.Forest S ∧ ∀ T, G.Forest T → (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e := by
  obtain ⟨t, hrun, hcost⟩ := kruskal_runsTo H key hc ω
  refine ⟨_, t, hrun, hcost, ?_⟩
  rw [readLabels_output]
  refine (presents_reordered H key h).weighted w
    (fun i j hij => hkey _ _ (permute_mono key hij)) ?_
  intro x hx
  obtain ⟨i, rfl⟩ := hcover x hx
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (permute key).injective i
  exact ⟨j, congrArg f hj⟩

def prices (f : Fin m ↪ E) (u : E → ℤ) (B : ℕ) (i : Fin m) := B - (u (f i)).toNat

theorem kruskal_int (h : Presents G H v f) (u : E → ℤ) (B : ℕ)
    (hB : ∀ i, u (f i) ≤ (B : ℤ)) (hcover : ∀ x, 0 < u x → ∃ i, f i = x)
    {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    let input := kruskalInput H (prices f u B)
    ∃ out t, RunsTo (wordSize c input) kruskal input ω out t ∧ t ≤ kruskalBound n m ∧
      let S := ((readLabels m out).map f).filter fun e => 0 < u e
      G.Forest S ∧ ∀ T, G.Forest T → (∑ e ∈ T, u e) ≤ ∑ e ∈ S, u e := by
  have hk : ∀ i j, prices f u B i ≤ prices f u B j →
      0 < (u (f j) : ℝ) → (u (f j) : ℝ) ≤ u (f i) := by
    intro i j hle hj
    have := hB j
    simp only [prices] at hle
    norm_cast at hj ⊢
    omega
  obtain ⟨out, t, hrun, hcost, hs, ho⟩ := kruskal_real H (prices f u B) h
    (fun x => (u x : ℝ)) hk (fun x hx => hcover x (by exact_mod_cast hx)) hc ω
  simp only [Int.cast_pos] at hs ho
  exact ⟨out, t, hrun, hcost, hs, fun T ht => by exact_mod_cast ho T ht⟩

end GraphicMI.Ram
