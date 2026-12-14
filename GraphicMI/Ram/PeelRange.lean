module

public import GraphicMI.Ram.PeelContract
public import GraphicMI.Ram.PeelData

/-! Validate every color in the raw column before using one as an
array offset. The column may contain arbitrary word values. -/

@[expose] public section
namespace GraphicMI.Ram.Peel
open WordRAM WordRAM.Sep WordRAM.Std Indexed.Validate

wram_def screen (m,a,c) {
  for i in 0 .. m {
    if mem[c+i] == 0 { return 0 }
    if a < mem[c+i] { return 0 }
  }
  return 1
}

def boundedColors (a : ℕ) (xs : List ℕ) (i : ℕ) :=
  ∀ j < i, 1 ≤ xs.getD j 0 ∧ xs.getD j 0 ≤ a

noncomputable def screenSpec (a : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args := ⨆ (c : ℕ), ⌜args = [xs.length,a,c]⌝ * Assn.list c xs
  post _ args r := ⨆ (c : ℕ), ⌜args = [xs.length,a,c] ∧ r = bit (boundedColors a xs xs.length)⌝ *
    Assn.list c xs

variable {m n w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m)) (a : ℕ) (xs : List ℕ)

theorem screen_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some screen) :
    Meets w p f ((screenSpec a xs).withCost fun _ _ => 40*xs.length+20) := by
  sep_enter ghost
  sep_for fun i => ⟨[xs.length,a,c,i],i ≤ xs.length ∧ boundedColors a xs i,
    30*(xs.length-i)+5,[Assn.list c xs]⟩
  · have hi : xs.getD i 0 = xs[i] := List.getD_eq_getElem _ _ hhi
    sep_step
    · sep_run
      exact (bit_false fun hh => by have := hh i hhi; omega).symm
    · sep_step
      · sep_run
        exact (bit_false fun hh => by have := hh i hhi; omega).symm
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
        · exact hinv_1 j h
        · omega
  · sep_run
    exact (bit_true hinv_1).symm

theorem invalid (hx : xs.length = m) (h : ¬ boundedColors a xs xs.length) :
    ¬valid G a xs := by
  intro hv
  exact h (fun i hi => hv.1 ⟨i,by omega⟩)

def color (hx : xs.length = m) (h : boundedColors a xs xs.length) (i : Fin m) : Fin (a+1) :=
  ⟨xs.getD i.val 0,Nat.lt_succ_of_le (h _ (by omega : i.val < xs.length)).2⟩

theorem as_colors (hx : xs.length = m) (h : boundedColors a xs xs.length) :
    xs = Indexed.colors (color a xs hx h) := by
  refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
  simp [Indexed.colors,color,hi]

theorem valid_iff (hx : xs.length = m) (h : boundedColors a xs xs.length) :
    valid G a xs ↔ (indexed G (color a xs hx h)).Forest Finset.univ := by
  rw [indexed_forest]
  constructor
  · intro hv j
    cases j using Fin.cases with
    | zero =>
      have he : (Finset.univ.filter fun i => color a xs hx h i = 0) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        have heq := congrArg Fin.val (Finset.mem_filter.mp hi).2
        change xs.getD i.val 0 = 0 at heq
        have := hv.1 i
        omega
      rw [he]
      simp [LGraph.Forest]
    | succ j =>
      simpa only [Fin.ext_iff,Fin.val_succ,color] using hv.2 j
  · intro hv
    refine ⟨fun i => h i (by omega),fun j => ?_⟩
    simpa only [Fin.ext_iff,Fin.val_succ,color] using hv j.succ

end GraphicMI.Ram.Peel
