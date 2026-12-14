module

public import GraphicMI.Ram.DenseData

/-! Count every label in the induced subgraph, including parallel labels. -/

@[expose] public section

namespace GraphicMI.Ram.Density
open WordRAM WordRAM.Sep WordRAM.Std

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin n))

def count (i : ℕ) := ((earlier i).filter fun e => e ∈ G.internal S).card

@[simp] theorem count_zero : count G S 0 = 0 := by simp [count]
@[simp] theorem count_full : count G S m = (G.internal S).card := by
  unfold count
  rw [earlier_all]
  congr 1
  ext e
  simp

theorem count_le (i : ℕ) : count G S i ≤ m :=
  (Finset.card_le_univ _).trans_eq (by simp)

theorem count_succ (i : ℕ) (hi : i < m) :
    count G S (i+1) =
    if G.src ⟨i,hi⟩ ∈ S ∧ G.dst ⟨i,hi⟩ ∈ S then count G S i + 1 else count G S i := by
  unfold count
  rw [earlier_succ ⟨i,hi⟩,Finset.filter_insert]
  simp only [LGraph.mem_internal]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

wram_def edges (m, src, dst, mask) {
  r := 0
  for i in 0 .. m {
    if mem[mask + mem[src+i]] == 1 {
      if mem[mask + mem[dst+i]] == 1 {
        r := r+1
      }
    }
  }
  return r
}

def edgeSpec : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (mask : ℕ),
    ⌜args = [m,src,dst,mask]⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list mask (Restrict.bitmap S)
  post _ args r := ⨆ (src : ℕ) (dst : ℕ) (mask : ℕ),
    ⌜args = [m,src,dst,mask] ∧ r = (G.internal S).card⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list mask (Restrict.bitmap S)

theorem edges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some edges) :
    Meets w p f ((edgeSpec G S).withCost fun _ _ => 55*m+20) := by
  have hs := src_length G
  have hd := dst_length G
  have hu := Restrict.bitmap_length S
  sep_enter
  sep_step
  sep_for fun i => ⟨[m,src,dst,mask,count G S i,i], i ≤ m, 42*(m-i)+5,
    [Assn.list src (srcCells G),Assn.list dst (dstCells G),Assn.list mask (Restrict.bitmap S)]⟩
  · have hx : (srcCells G)[i]'(by omega) < n := by simp [srcCells]
    have hy : (dstCells G)[i]'(by omega) < n := by simp [dstCells]
    have cx : (Restrict.bitmap S)[(srcCells G)[i]]'(by omega) = 1 ↔ G.src ⟨i,hhi⟩ ∈ S := by
      simp [Restrict.bitmap,srcCells]
    have cy : (Restrict.bitmap S)[(dstCells G)[i]]'(by omega) = 1 ↔ G.dst ⟨i,hhi⟩ ∈ S := by
      simp [Restrict.bitmap,dstCells]
    have hk := count_le G S (i+1)
    have he := count_succ G S i hhi
    sep_step
    · have hx' := cx.mp hcond
      sep_step
      · have hy' := cy.mp hcond_1
        rw [ite_eq_left (And.intro hx' hy')] at he
        sep_run
      · have hy' := mt cy.mpr hcond_1
        simp only [hy',and_false,ite_false] at he
        sep_run
    · have hx' := mt cx.mpr hcond
      simp only [hx',false_and,ite_false] at he
      sep_run
  · sep_run

end GraphicMI.Ram.Density
