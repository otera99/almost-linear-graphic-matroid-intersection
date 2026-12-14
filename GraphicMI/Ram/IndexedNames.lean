module

public import GraphicMI.Ram.Indexed

/-! Form the two arrays of paired names using one scan of the indices. -/

@[expose] public section

namespace GraphicMI.Ram.Indexed
open WordRAM WordRAM.Sep WordRAM.Std

wram_def pairNames (n, m, src, dst, idx, u, v) {
  for i in 0 .. m {
    base := mem[idx + i] * n
    mem[u + i] := base + mem[src + i]
    mem[v + i] := base + mem[dst + i]
  }
  return 0
}

variable {n m k : ℕ} (G : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)

def colors := List.ofFn fun i => (c i).val

def xs := List.ofFn fun i => code (c i, G.src i)
def ys := List.ofFn fun i => code (c i, G.dst i)

@[simp] theorem colors_length : (colors c).length = m := List.length_ofFn
@[simp] theorem xs_length : (xs G c).length = m := List.length_ofFn
@[simp] theorem ys_length : (ys G c).length = m := List.length_ofFn

theorem names_eq : List.ofFn (keys G c) = xs G c ++ ys G c :=
  Compact.input_arrays (graph G c) (Function.Embedding.refl _) code

def pairSpec : Spec (List ℕ × List ℕ) where
  pre := fun (a,b) args => ⨆ (src : ℕ) (dst : ℕ) (idx : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [n,m,src,dst,idx,u,v] ∧ a.length = m ∧ b.length = m⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list idx (colors c) *
    Assn.list u a * Assn.list v b
  post := fun _ args r => ⨆ (src : ℕ) (dst : ℕ) (idx : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [n,m,src,dst,idx,u,v] ∧ r = 0⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list idx (colors c) *
    Assn.list u (xs G c) * Assn.list v (ys G c)

set_option maxHeartbeats 1000000 in
theorem pair_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hb : ∀ i, (c i).val * n + n < 2 ^ w) (hp : p.procs[f]? = some pairNames) :
    Meets w p f ((pairSpec G c).withCost fun _ _ => 60 * m + 20) := by
  have hx := xs_length G c
  have hy := ys_length G c
  have hs := src_length G
  have hd := dst_length G
  have hk := colors_length c
  sep_enter ⟨a,b⟩
  sep_for (fun i (j : ℕ) => ⟨[n,m,src,dst,idx,u,v,i,j], i ≤ m, 50 * (m-i) + 5,
    [Assn.list src (srcCells G), Assn.list dst (dstCells G), Assn.list idx (colors c),
     Assn.list u ((xs G c).take i ++ a.drop i),
     Assn.list v ((ys G c).take i ++ b.drop i)]⟩) with j
  · have hbound : (colors c)[i]'(by omega) * n + n < 2 ^ w := by
      simpa [colors] using hb ⟨i,hhi⟩
    have hs' : (srcCells G)[i]'(by omega) < n := by simp [srcCells]
    have hd' : (dstCells G)[i]'(by omega) < n := by simp [dstCells]
    sep_run
    · apply set_take_append_drop (by omega) (by omega)
      simp [xs, code, colors, srcCells, hbase]
    · apply set_take_append_drop (by omega) (by omega)
      simp [ys, code, colors, dstCells, hbase]
  · sep_run
    · exact take_append_drop_eq hx.le h.le
    · exact take_append_drop_eq hy.le h_1.le

end GraphicMI.Ram.Indexed
