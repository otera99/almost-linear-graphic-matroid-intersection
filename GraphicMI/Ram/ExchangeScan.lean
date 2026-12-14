module

public import GraphicMI.Ram.ExchangeRow
public import GraphicMI.Ram.EulerPrepare

/-!
# Clearing exactly the decoded outputs

The labels are scanned in reverse order as in `ExchangeMask.scan`.
The invariant spends 50 credits per actual gate probe. Thus the
procedure can subsequently use the disjoint-path bound for all rows.
-/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Sep Gates Euler MaxFlow.Euler.Indexed

variable {V E D O : Type*} {G : LGraph V E} {N : Gates E O D} {m d w : ℕ}
  (idx : E ≃ Fin m) (gd : D ≃ Fin d) (H : N.Realization G)
  (f : Arc E O D → ℕ) (bound : ℕ) (u : Vector Bool m) (sel : E → Bool)

def mask := bitList idx (get idx u)
@[simp] theorem mask_length : (mask idx u).length = m := by simp [mask,bitList]
@[simp] theorem bitList_length : (bitList idx sel).length = m := table_length _ _

theorem mask_set [DecidableEq E] (e : E) :
    (mask idx u).set (idx e).val 0 = mask idx (put idx u e false) := by
  unfold mask bitList
  rw [table_set,get_put]
  congr 1
  funext x
  by_cases h : x = e <;> simp [h]

def scan (i : ℕ) := ExchangeMask.scan idx u sel (H.row bound f) (suffix idx i)

theorem scan_nil : scan idx H f bound u sel 0 = (u,0) := by
  simp [scan,ExchangeMask.scan]

theorem scan_step {i : ℕ} (hi : i < m) :
    let e := idx.symm ⟨m-1-i,by omega⟩
    let z := scan idx H f bound u sel i
    scan idx H f bound u sel (i+1) = if sel e then
      (put idx z.1 (H.row bound f e).1 false,z.2 + (H.row bound f e).2) else z := by
  simp only [scan,suffix_step idx i hi,ExchangeMask.scan,List.reverse_cons,List.foldl_append,
    List.foldl_cons,List.foldl_nil,ExchangeMask.clear]

wram_def clearRows (read : ℕ) (m,bound,sel,start,flow,up,out,msk) {
  for i in 0 .. m {
    j := m-1-i
    if mem[sel+j] {
      l := read(flow,up,out,bound,j,mem[start+j])
      mem[msk+l] := 0
    }
  }
  return 0
}

def clearSpec : Spec Unit where
  pre _ args := ⨆ (selected : ℕ) (start : ℕ) (flow : ℕ) (up : ℕ) (out : ℕ) (msk : ℕ),
    ⌜args = [m,bound,selected,start,flow,up,out,msk]⌝ *
      Assn.list selected (bitList idx sel) * Assn.list start (starts idx gd f N) *
      Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
      Assn.list out (labels idx gd H) * Assn.list msk (mask idx u)
  post _ args r := ⨆ (selected : ℕ) (start : ℕ) (flow : ℕ) (up : ℕ) (out : ℕ) (msk : ℕ),
    ⌜args = [m,bound,selected,start,flow,up,out,msk] ∧ r=0⌝ *
      Assn.list selected (bitList idx sel) * Assn.list start (starts idx gd f N) *
      Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
      Assn.list out (labels idx gd H) *
      Assn.list msk (mask idx (scan idx H f bound u sel m).1)

variable [DecidableEq E]

set_option maxHeartbeats 1800000 in
theorem clear_meets {p : Program} {j read chase : ℕ}
    (hp : p.procs[j]? = some (clearRows read))
    (hr : p.procs[read]? = some (readRow chase))
    (hc : p.procs[chase]? = some follow) (hw : 1 < 2^w) :
    Meets w p j ((clearSpec idx gd H f bound u sel).withCost fun _ _ =>
      110*m + 50*(scan idx H f bound u sel m).2 + 25) := by
  have hread := row_meets idx gd H f bound hr hc hw
  have hsel := bitList_length idx sel
  have hst : (starts idx gd f N).length = m := table_length _ _
  have h0 := scan_nil idx H f bound u sel
  sep_enter
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[m,bound,selected,start,flow,up,out,msk,i,t.1,t.2],i ≤ m,
      100*(m-i) + 50*((scan idx H f bound u sel m).2 - (scan idx H f bound u sel i).2 : ℤ)+4,
      [Assn.list selected (bitList idx sel),Assn.list start (starts idx gd f N),
       Assn.list flow (table gd (exitFlow f)),Assn.list up (parent gd N),
       Assn.list out (labels idx gd H),Assn.list msk (mask idx (scan idx H f bound u sel i).1)]⟩)
    with ⟨j₀,l₀⟩
  · let e := idx.symm ⟨m-1-i,by omega⟩
    have hj : (idx e).val = m-1-i := by simp [e]
    have hh : (bitList idx sel)[m-1-i]'(by omega) = (sel e).toNat := by simp [bitList,table,e]
    have hx : (starts idx gd f N)[m-1-i]'(by omega) = ptr gd (N.entry e (firstSide f e)) := by
      simp [starts,table,e]
    have hl := mask_length idx (scan idx H f bound u sel i).1
    have hs := scan_step idx H f bound u sel hhi
    dsimp only at hs
    iterate 2 sep_step
    · subst j_1
      have hy : sel e = true := by cases he : sel e <;> simp [he] at hh <;> first | rfl | omega
      rw [ite_eq_left hy] at hs
      have hcnt := congrArg Prod.snd hs
      have hnext := congrArg Prod.fst hs
      dsimp only at hcnt hnext
      have hz := mask_set idx (scan idx H f bound u sel i).1 (H.row bound f e).1
      sep_step from e
      sep_run
      all_goals subst_vars; first | (simp only [hnext,hz]; rfl) | (rw [hcnt]; unfold e; omega)
    · subst j_1
      have hy : ¬ sel e = true := by intro he; rw [he,Bool.toNat_true] at hh; omega
      rw [ite_eq_right hy] at hs
      have hcnt := congrArg Prod.snd hs
      have hnext := congrArg Prod.fst hs
      sep_run
  · sep_run

end GraphicMI.Ram.Exchange
