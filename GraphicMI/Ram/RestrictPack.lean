module

public import GraphicMI.Ram.RestrictOrder

/-! A linear RAM scan compacts the two endpoint columns into scratch space. -/

@[expose] public section

namespace GraphicMI.Ram.Restrict
open WordRAM WordRAM.Sep WordRAM.Std

wram_def pack (m, src, dst, mask, u, v) {
  k := 0
  for i in 0 .. m {
    if mem[mask + i] == 1 {
      mem[u + k] := mem[src + i]
      mem[v + k] := mem[dst + i]
      k := k + 1
    }
  }
  return k
}

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))

def packSpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (src : ℕ) (dst : ℕ) (mask : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [m,src,dst,mask,u,v] ∧ xs.length = m ∧ ys.length = m⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list mask (bitmap S) *
    Assn.list u xs * Assn.list v ys
  post := fun (xs, ys) args k => ⨆ (src : ℕ) (dst : ℕ) (mask : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [m,src,dst,mask,u,v] ∧ k = S.card⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) *
    Assn.list u (srcCells (G.restrict (index S)) ++ xs.drop S.card) *
    Assn.list v (dstCells (G.restrict (index S)) ++ ys.drop S.card)

set_option maxHeartbeats 1000000 in
theorem pack_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some pack) :
    Meets w p f ((packSpec G S).withCost fun _ _ => 70 * m + 20) := by
  have hsrc := src_length G
  have hdst := dst_length G
  have hmask := bitmap_length S
  sep_enter ⟨xs,ys⟩
  sep_step
  sep_for fun i => ⟨[m,src,dst,mask,u,v,size S i,i], i ≤ m, 55 * (m-i) + 5,
    [Assn.list src (srcCells G), Assn.list dst (dstCells G), Assn.list mask (bitmap S),
     Assn.list u (buf S (fun e => (G.src e).val) xs i),
     Assn.list v (buf S (fun e => (G.dst e).val) ys i)]⟩
  · have hu := buf_length S (fun e => (G.src e).val) xs h i hhi.le
    have hv := buf_length S (fun e => (G.dst e).val) ys h_1 i hhi.le
    have hk := size_le S i
    sep_step
    · have he := (bit S i hhi).mp hcond
      have hsz : size S (i+1) = size S i + 1 := by simp [size, kept_succ S i hhi, he]
      sep_run
      · simpa [srcCells] using buf_write S (fun e => (G.src e).val) xs h i hhi he
      · simpa [dstCells] using buf_write S (fun e => (G.dst e).val) ys h_1 i hhi he
    · have hn := mt (bit S i hhi).mpr hcond
      have hsz : size S (i+1) = size S i := by simp [size, kept_succ S i hhi, hn]
      sep_run <;> simp [buf, kept_succ S i hhi, hn, hsz]
  · sep_run
    · exact buf_full S (fun e => (G.src e).val) xs
    · exact buf_full S (fun e => (G.dst e).val) ys

end GraphicMI.Ram.Restrict
