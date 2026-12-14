module

public import GraphicMI.Ram.ChildGather
public import GraphicMI.Ram.NormalizeMask

/-! A single-graph scan preserves the unused suffix of the label
buffer for the two endpoint columns. -/

@[expose] public section

namespace GraphicMI.Ram.PackTrial

open WordRAM WordRAM.Sep WordRAM.Std Normalize Child

wram_def mark (m,s,t,mask,labels) {
  k := 0
  for i in 0 .. m {
    if (mem[s+i] == mem[t+i]) {
      mem[mask+i] := 0
    } else {
      mem[mask+i] := 1
      mem[labels+k] := i
      k := k+1
    }
  }
  return k
}

variable {n m w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))


def markSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (mask : ℕ) (labels : ℕ),
    ⌜args = [m,s,t,mask,labels]⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.free mask m * Assn.free labels (3*m)
  post _ args k := ⨆ (s : ℕ) (t : ℕ) (mask : ℕ) (labels : ℕ),
    ⌜args = [m,s,t,mask,labels] ∧ k = (live G G).card⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list mask (Restrict.bitmap (live G G)) *
    Assn.list labels (filtered (live G G) Fin.val) *
    Assn.free (labels+(live G G).card) (3*m-(live G G).card)

theorem row (i : ℕ) (hi : i < m) :
    (if (srcCells G)[i]'(by simp [hi]) = (dstCells G)[i]'(by simp [hi]) then 1 else 0) = 0 ↔
      (⟨i,hi⟩ : Fin m) ∈ live G G := by
  simp [LGraph.Active,srcCells,dstCells,←Fin.ext_iff]

set_option maxHeartbeats 1600000 in
theorem mark_meets (hw : 2 < 2^w) (hp : p.procs[f]? = some mark) :
    Meets w p f ((markSpec G).withCost fun _ _ => 80*m+30) := by
  let S := live G G
  have hs := src_length G
  have ht := dst_length G
  have hm := Restrict.bitmap_length S
  have hr := List.length_replicate (n := m) (a := (0:ℕ))
  sep_enter ghost
  sep_apply Child.split_free labels (3*m) (by omega : m ≤ 3*m)
  unfold Assn.free
  sep_step
  sep_for fun i => ⟨[m,s,t,mask,labels,Restrict.size S i,i],i ≤ m,70*(m-i)+6,
    [Assn.list s (srcCells G),Assn.list t (dstCells G),
      Assn.list mask ((Restrict.bitmap S).take i ++ (List.replicate m 0).drop i),
      Assn.list labels (Restrict.buf S Fin.val (List.replicate m 0) i), Assn.list (labels+m) (List.replicate (3*m-m) 0)]⟩
  · have hz := Restrict.buf_length S Fin.val (List.replicate m 0) hr i hhi.le
    have hk := Restrict.size_le S i
    have he := row G i hhi
    sep_step
    · have hn : (⟨i,hhi⟩ : Fin m) ∉ S := mt he.mpr (by simp [hcond])
      have hb : (Restrict.bitmap S)[i]'(by omega) = 0 := by simp [Restrict.bitmap,hn]
      have hsz : Restrict.size S (i+1) = Restrict.size S i := by
        simp [Restrict.size,Restrict.kept_succ S i hhi,hn]
      sep_run
      · exact set_take_append_drop (by omega) (by omega) hb
      · simp [Restrict.buf,Restrict.kept_succ S i hhi,hn,hsz]
    · have ha : (⟨i,hhi⟩ : Fin m) ∈ S := he.mp (by simp [hcond])
      have hb := (Restrict.bit S i hhi).mpr ha
      have hsz : Restrict.size S (i+1) = Restrict.size S i + 1 := by
        simp [Restrict.size,Restrict.kept_succ S i hhi,ha]
      sep_run
      · exact set_take_append_drop (by omega) (by omega) hb
      · exact Restrict.buf_write S Fin.val (List.replicate m 0) hr i hhi ha
  · have hdone := Child.finish_free S Fin.val labels (3*m) (by omega)
    have hsecond : Assn.list (labels+m) (List.replicate (3*m-m) 0) =
        Assn.free (labels+m) (3*m-m) := rfl
    sep_apply hsecond
    sep_apply hdone
    sep_run
    exact take_append_drop_eq hm.le hr.le
    exact Restrict.size_full S

end GraphicMI.Ram.PackTrial
