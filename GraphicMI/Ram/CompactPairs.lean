module

public import GraphicMI.Ram.Records

/-! Tag every endpoint with its array position before sorting. -/

@[expose] public section

namespace GraphicMI.Ram.Compact
open WordRAM WordRAM.Sep WordRAM.Std

variable {l : ℕ} (key : Fin l → ℕ)

def pair (i : Fin l) := [key i, i.val]
def pairs := (List.finRange l).map (pair key)
def sorted := (pairs key).mergeSort (keyLe 0)

@[simp] theorem pairs_length : (pairs key).length = l := by simp [pairs]

theorem pairs_uniform : Uniform 2 (pairs key) := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rfl

@[simp] theorem pairs_flat : (pairs key).flatten.length = l * 2 := by
  rw [(pairs_uniform key).length_flatten, pairs_length]

theorem sorted_eq : sorted key = (order key).map (pair key) :=
  (List.map_mergeSort (l := List.finRange l) (r := fun i j => decide (key i ≤ key j))
    (s := keyLe 0) (f := pair key) (fun _ _ _ _ => rfl)).symm

@[simp] theorem sorted_length : (sorted key).length = l := by simp [sorted_eq]

theorem sorted_uniform : Uniform 2 (sorted key) :=
  (pairs_uniform key).perm (List.mergeSort_perm _ _)

@[simp] theorem sorted_flat : (sorted key).flatten.length = l * 2 := by
  rw [(sorted_uniform key).length_flatten, sorted_length]

theorem pair_get (i : ℕ) (hi : i < l) (j : ℕ) (hj : j < 2) :
    (pairs key).flatten[i*2+j]'(by rw [pairs_flat]; omega) =
      (pair key ⟨i,hi⟩)[j]'hj := by
  rw [(pairs_uniform key).getElem_flatten (by simpa using hi) hj]
  simp [pairs]
  rfl

theorem sorted_get (i : ℕ) (hi : i < l) (j : ℕ) (hj : j < 2) :
    (sorted key).flatten[i*2+j]'(by rw [sorted_flat]; omega) =
      (pair key (permute key ⟨i,hi⟩))[j]'hj := by
  rw [(sorted_uniform key).getElem_flatten (by simpa using hi) hj]
  simp [sorted_eq, permute]

wram_def tag (a, l, d) {
  for i in 0 .. l {
    mem[d + i * 2] := mem[a + i]
    mem[d + (i * 2 + 1)] := i
  }
  return 0
}

def tagSpec : Spec (List ℕ) where
  pre xs args := ⨆ (a : ℕ) (d : ℕ), ⌜args = [a,l,d] ∧ xs.length = l*2⌝ *
    Assn.list a (List.ofFn key) * Assn.list d xs * $ (50 * (l : ℤ) + 25)
  post _ args v := ⨆ (a : ℕ) (d : ℕ), ⌜args = [a,l,d] ∧ v = 0⌝ *
    Assn.list a (List.ofFn key) * Assn.list d (pairs key).flatten

theorem tag_step (xs : List ℕ) (hx : xs.length = l*2) (i : ℕ) (hi : i < l) :
    let ps := (pairs key).flatten
    (((ps.take (i*2) ++ xs.drop (i*2)).set (i*2)
        ((List.ofFn key)[i]'(by simpa using hi))).set (i*2+1) i) =
      ps.take ((i+1)*2) ++ xs.drop ((i+1)*2) := by
  have h0 : (pairs key).flatten[i*2]'(by rw [pairs_flat]; omega) =
      (List.ofFn key)[i]'(by simpa using hi) := by
    simpa [pair] using pair_get key i hi 0 (by decide)
  have h1 : (pairs key).flatten[i*2+1]'(by rw [pairs_flat]; omega) = i :=
    pair_get key i hi 1 (by decide)
  dsimp only
  have he := (pairs_flat key).trans hx.symm
  rw [set_take_append_drop _ he.le h0, set_take_append_drop _ he.le h1, Nat.succ_mul]

theorem tag_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some tag) : Meets w p f (tagSpec key) := by
  have hlen : (List.ofFn key).length = l := List.length_ofFn
  have hflat := pairs_flat key
  sep_enter xs
  sep_for fun i => ⟨[a, l, d, i], i ≤ l, 37 * (l-i) + 4,
    [Assn.list a (List.ofFn key),
      Assn.list d ((pairs key).flatten.take (i*2) ++ xs.drop (i*2))]⟩
  · sep_run
    exact tag_step key xs h i hhi
  · sep_run
    exact take_append_drop_eq hflat.le h.le

end GraphicMI.Ram.Compact
