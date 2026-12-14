module

public import GraphicMI.Ram.ChildGather
public import GraphicMI.Ram.Perturb

/-! Delete loops in either graph by a shared, stable label scan.
The original label of the i-th input row is i. Parallel edges stay distinct. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep WordRAM.Std

wram_def mark (m,s,t,u,v,mask,labels) {
  k := 0
  for i in 0 .. m {
    if (mem[s+i] == mem[t+i])+(mem[u+i] == mem[v+i]) {
      mem[mask+i] := 0
    } else {
      mem[mask+i] := 1
      mem[labels+k] := i
      k := k+1
    }
  }
  return k
}

variable {n r m w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m))

def live := Finset.univ.filter (G.Active H)

@[simp] theorem mem_live (e : Fin m) : e ∈ live G H ↔ G.Active H e := by simp [live]

theorem live_le : (live G H).card ≤ m := (live G H).card_le_univ.trans_eq (by simp)

def markSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ) (mask : ℕ) (labels : ℕ),
    ⌜args = [m,s,t,u,v,mask,labels]⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells H) * Assn.list v (dstCells H) *
    Assn.free mask m * Assn.free labels m
  post _ args k := ⨆ (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ) (mask : ℕ) (labels : ℕ),
    ⌜args = [m,s,t,u,v,mask,labels] ∧ k = (live G H).card⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells H) * Assn.list v (dstCells H) *
    Assn.list mask (Restrict.bitmap (live G H)) *
    Assn.list labels (Perturb.indices (Restrict.index (live G H)))

theorem row {i : ℕ} (hi : i < m) :
    let sum := (if (srcCells G)[i]'(by simp [hi]) = (dstCells G)[i]'(by simp [hi]) then 1 else 0) +
      (if (srcCells H)[i]'(by simp [hi]) = (dstCells H)[i]'(by simp [hi]) then 1 else 0)
    sum ≤ 2 ∧ (sum = 0 ↔ (⟨i,hi⟩ : Fin m) ∈ live G H) := by
  dsimp only
  constructor
  · split <;> split <;> omega
  simp [LGraph.Active,srcCells,dstCells,←Fin.ext_iff]

set_option maxHeartbeats 1600000 in
theorem mark_meets (hw : 2 < 2^w) (hp : p.procs[f]? = some mark) :
    Meets w p f ((markSpec G H).withCost fun _ _ => 80*m+30) := by
  let S := live G H
  have hs := src_length G
  have ht := dst_length G
  have hu := src_length H
  have hv := dst_length H
  have hm := Restrict.bitmap_length S
  have hr := List.length_replicate (n := m) (a := (0:ℕ))
  sep_enter ghost
  unfold Assn.free
  sep_step
  sep_for fun i => ⟨[m,s,t,u,v,mask,labels,Restrict.size S i,i],i ≤ m,70*(m-i)+6,
    [Assn.list s (srcCells G),Assn.list t (dstCells G),Assn.list u (srcCells H),Assn.list v (dstCells H),
      Assn.list mask ((Restrict.bitmap S).take i ++ (List.replicate m 0).drop i),
      Assn.list labels (Restrict.buf S Fin.val (List.replicate m 0) i)]⟩
  · have hz := Restrict.buf_length S Fin.val (List.replicate m 0) hr i hhi.le
    have hk := Restrict.size_le S i
    obtain ⟨hx,he⟩ := row G H hhi
    sep_step
    · have hn : (⟨i,hhi⟩ : Fin m) ∉ S := mt he.mpr hcond
      have hb : (Restrict.bitmap S)[i]'(by omega) = 0 := by simp [Restrict.bitmap,hn]
      have hsz : Restrict.size S (i+1) = Restrict.size S i := by
        simp [Restrict.size,Restrict.kept_succ S i hhi,hn]
      sep_run
      · exact set_take_append_drop (by omega) (by omega) hb
      · simp [Restrict.buf,Restrict.kept_succ S i hhi,hn,hsz]
    · have ha : (⟨i,hhi⟩ : Fin m) ∈ S := he.mp hcond
      have hb := (Restrict.bit S i hhi).mpr ha
      have hsz : Restrict.size S (i+1) = Restrict.size S i + 1 := by
        simp [Restrict.size,Restrict.kept_succ S i hhi,ha]
      sep_run
      · exact set_take_append_drop (by omega) (by omega) hb
      · exact Restrict.buf_write S Fin.val (List.replicate m 0) hr i hhi ha
  · have hdone : Assn.list labels (Restrict.buf S Fin.val (List.replicate m 0) m) =
        Assn.list labels (Perturb.indices (Restrict.index S)) *
        Assn.list (labels+S.card) ((List.replicate m 0).drop S.card) := by
      rw [Restrict.buf_full,Assn.list_append,List.length_ofFn]
      rfl
    sep_apply hdone
    sep_run
    exact take_append_drop_eq hm.le hr.le
    exact Restrict.size_full S

end GraphicMI.Ram.Normalize
