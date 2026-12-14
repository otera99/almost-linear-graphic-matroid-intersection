module

public import GraphicMI.Ram.Records

/-! Extract the two endpoint columns after sorting the records. -/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Sep WordRAM.Std

wram_def columns (a, m, src, dst) {
  for i in 0 .. m {
    mem[src + i] := mem[a + (i * 4 + 2)]
    mem[dst + i] := mem[a + (i * 4 + 3)]
  }
  return 0
}

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ)

def columnsSpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [a, m, src, dst] ∧ xs.length = m ∧ ys.length = m⌝ *
      Assn.list a (sortedRows H key).flatten * Assn.list src xs * Assn.list dst ys
  post := fun _ args v => ⨆ (a : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [a, m, src, dst] ∧ v = 0⌝ * Assn.list a (sortedRows H key).flatten *
      Assn.list src (srcCells (reordered H key)) * Assn.list dst (dstCells (reordered H key))

theorem columns_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some columns) :
    Meets w p f ((columnsSpec H key).withCost fun _ _ => 50 * m + 16) := by
  have hlen := rows_flat H key
  have hx := src_length (reordered H key)
  have hy := dst_length (reordered H key)
  sep_enter ⟨xs, ys⟩
  sep_for fun i => ⟨[a, m, src, dst, i], i ≤ m, 38 * (m - i) + 4,
    [Assn.list a (sortedRows H key).flatten,
     Assn.list src ((srcCells (reordered H key)).take i ++ xs.drop i),
     Assn.list dst ((dstCells (reordered H key)).take i ++ ys.drop i)]⟩
  · sep_run
    · exact set_take_append_drop (by omega) (by omega) (sorted_src H key i hhi).symm
    · exact set_take_append_drop (by omega) (by omega) (sorted_dst H key i hhi).symm
  · sep_run
    · exact take_append_drop_eq hx.le h.le
    · exact take_append_drop_eq hy.le h_1.le

/-- Uniform numerical constants for sorting records by merge sort. -/
theorem sort_meets {w : ℕ} {p : Program} {f mg cp cs : ℕ}
    (hp : p.procs[f]? = some (msortRec mg cp f))
    (hm : p.procs[mg]? = some (mergeRec cs)) (hc : p.procs[cp]? = some copy)
    (hs : p.procs[cs]? = some copySlice) :
    Meets w p f ((msortRecSpec w).withCost fun x _ =>
      (x.2.2.1 + 1) * msortCost 71 17 x.1.length) := by
  have hs' := copySlice_meets (w := w) hs
  have hm' := mergeRec_meets (Kc := 21) hm (hs'.withCost_mono (by intros; omega))
  refine msortRec_meets hp (hm'.withCost_mono ?_) ((copy_meets hc).withCost_mono ?_)
  · intros
    wr_nlinarith
  · intros
    omega

end GraphicMI.Ram
