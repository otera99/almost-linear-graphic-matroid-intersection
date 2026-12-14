module

public import GraphicMI.Ram.Components

/-!
# A Word RAM procedure for spanning forests and independence tests

Input arrays store the two endpoints of each edge in label order. The
procedure writes one output bit per edge and returns the number selected.
Equality of the return value and m is the independence test.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Sep WordRAM.Std

wram_def scan (initP findP unionP : ℕ) (a, n, m, src, dst, out) {
  count := initP(a, n)
  for i in 0 .. m {
    x := mem[src + i]
    y := mem[dst + i]
    r := findP(a, x)
    s := findP(a, y)
    if r == s {
      mem[out + i] := 0
    } else {
      z := unionP(a, n, x, y)
      mem[out + i] := 1
      count := count + 1
    }
  }
  return count
}

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m))

noncomputable def scanSpec : Spec (List ℕ × List ℕ) where
  pre := fun (ws, old) args => ⨆ (a : ℕ) (src : ℕ) (dst : ℕ) (out : ℕ),
    ⌜args = [a, n, m, src, dst, out] ∧ ws.length = 2 * n ∧ old.length = m⌝ *
      Assn.list a ws * Assn.list src (srcCells G) * Assn.list dst (dstCells G) *
      Assn.list out old
  post := fun _ args v => ⨆ (a : ℕ) (src : ℕ) (dst : ℕ) (out : ℕ),
    ⌜args = [a, n, m, src, dst, out] ∧ v = (selected G m).card⌝ *
      state G m a * Assn.list src (srcCells G) * Assn.list dst (dstCells G) *
      Assn.list out (flags G)

def scanCost (n m : ℕ) : ℕ := 25 * n + 60 + m * (4 * ufFindCost n + 150)

set_option maxHeartbeats 1200000 in
theorem scan_meets {w : ℕ} {p : Program} {f initP findP unionP : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (scan initP findP unionP))
    (hi : p.procs[initP]? = some ufInit) (hf : p.procs[findP]? = some ufFind)
    (hu : p.procs[unionP]? = some (ufUnion findP)) :
    Meets w p f ((scanSpec G).withCost fun _ _ => scanCost n m) := by
  have hinit := ufInit_meets hw hi
  have hfind := ufFind_meets (w := w) hf
  have hunion := ufUnion_meets (F := ufFindCost) hu hfind
  sep_enter ⟨ws, old⟩
  sep_step
  sep_apply state_intro (a := a) (components_init G)
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[a, n, m, src, dst, out, (selected G i).card, i, t.1, t.2.1, t.2.2.1,
      t.2.2.2.1, t.2.2.2.2], i ≤ m,
    (m - i) * (4 * ufFindCost n + 140) + 5,
    [state G i a, Assn.list src (srcCells G), Assn.list dst (dstCells G),
      Assn.list out ((flags G).take i ++ old.drop i)]⟩) with ⟨t₁, t₂, t₃, t₄, t₅⟩
  · have hs := src_length G
    have hd := dst_length G
    have ho := flags_length G
    have hx : (srcCells G)[i]'(by omega) < n := by simp [srcCells]
    have hy : (dstCells G)[i]'(by omega) < n := by simp [dstCells]
    sep_apply state_eq G i a
    iterate 5 sep_step
    · have he : S (G.src ⟨i, hhi⟩) = S (G.dst ⟨i, hhi⟩) := by
        simpa [hx_1, hy_1, srcCells, dstCells] using hcond
      have hstep := h_2.skip_step hhi he
      sep_apply state_intro (a := a) (h_2.skip hhi he)
      sep_run
      exact set_take_append_drop (by omega) (by omega) hstep.2
    · have he : S (G.src ⟨i, hhi⟩) ≠ S (G.dst ⟨i, hhi⟩) := by
        simpa [hx_1, hy_1, srcCells, dstCells] using hcond
      have hstep := h_2.take_step hhi he
      have hle := selected_card G i
      sep_step
      have hmerge : IsUnion n S (G.src ⟨i, hhi⟩) (G.dst ⟨i, hhi⟩) z S' := by
        simpa [hx_1, hy_1, srcCells, dstCells] using h_3
      sep_apply state_intro (a := a) (h_2.merge hhi hmerge)
      sep_run
      exact set_take_append_drop (by omega) (by omega) hstep.2
  · sep_run
    exact take_append_drop_eq (flags_length G).le h_1.le
  · simp only [scanCost, Nat.sub_zero]
    push_cast
    wr_nlinarith

end GraphicMI.Ram
