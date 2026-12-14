module

public import GraphicMI.Ram.CentroidWrite

/-! The branch column and the two endpoint arrays determine the next
component representatives. No search or pairwise comparisons are needed. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Columns

open LGraph TreeCuts Search.Indexed EntryScan WordRAM WordRAM.Sep WordRAM.Std

wram_def advance (n,src,dst,br,key) {
  for i in 0 .. n {
    e := mem[br+i]
    if e {
      x := mem[src+(e-1)]
      if mem[br+x] {
        mem[key+i] := x
      } else {
        mem[key+i] := mem[dst+(e-1)]
      }
    } else {
      mem[key+i] := i
    }
  }
  return 0
}

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (t : Layer n m) (i : Fin n)

theorem nonzero :
    (branches t)[i.val] ≠ 0 ↔ (get some none t i).isSome := by
  rw [br_at]
  cases get some none t i <;> simp [brCode,branchId,optIndex]

theorem follow (h : (branches t)[i.val] ≠ 0) :
    ∃ e : Fin m, (branches t)[i.val] = e.val+1 ∧
      Assembly.rowKey G some t i =
        if (branches t)[(G.src e).val] ≠ 0 then G.src e else G.dst e := by
  rw [br_at] at h
  rw [br_at,Assembly.rowKey]
  cases h' : get some none t i with
  | none => rw [h'] at h; exact (h rfl).elim
  | some r =>
    refine ⟨r.branch,rfl,?_⟩
    simp only [nonzero]
    rfl

theorem center (h : (branches t)[i.val] = 0) : Assembly.rowKey G some t i = i := by
  have he : get some none t i = none := by
    have hn := mt (nonzero t i).mpr (not_not.mpr h)
    simpa using hn
  simp [Assembly.rowKey,he]

def nextSpec : Spec (List ℕ) where
  pre xs args :=
    ⨆ (src : ℕ) (dst : ℕ) (br : ℕ) (key : ℕ),
    ⌜args = [n,src,dst,br,key] ∧ xs.length = n⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list br (branches t) * Assn.list key xs
  post _ args r :=
    ⨆ (src : ℕ) (dst : ℕ) (br : ℕ) (key : ℕ),
    ⌜args = [n,src,dst,br,key] ∧ r = 0⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list br (branches t) * Assn.list key (names (Assembly.rowKey G some t))

set_option maxHeartbeats 1200000 in
theorem advance_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some advance) :
    Meets w p f ((nextSpec G t).withCost fun _ _ => 85*n+20) := by
  have hs := names_length G.src
  have hd := names_length G.dst
  have hb := branches_len t
  have hk := names_length (Assembly.rowKey G some t)
  sep_enter xs
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[n,src,dst,br,key,i,q.1,q.2],i ≤ n,70*(n-i)+6,
    [Assn.list src (names G.src),Assn.list dst (names G.dst),
     Assn.list br (branches t),
     Assn.list key ((names (Assembly.rowKey G some t)).take i ++ xs.drop i)]⟩) with ⟨a,b⟩
  · let j : Fin n := ⟨i,hhi⟩
    iterate 2 sep_step
    · obtain ⟨v,heq,hk'⟩ := follow G t j (by rwa [← he])
      dsimp only [j] at heq hk'
      rw [heq] at he
      subst e
      have hv := v.isLt
      have hx' : (names G.src)[v.val] = (G.src v).val := by simp [names]
      have hl := (G.src v).isLt
      sep_step
      rw [hx'] at hx
      subst x
      sep_step
      · rw [ite_eq_left hcond_1] at hk'
        sep_run
        exact set_take_append_drop (by omega) (by omega) (by simp [names,hk'])
      · rw [ite_eq_right (not_not.mpr hcond_1)] at hk'
        sep_run
        exact set_take_append_drop (by omega) (by omega) (by simp [names,hk'])
    · have hk' := center G t j (by rwa [← he])
      dsimp only [j] at hk'
      sep_run
      exact set_take_append_drop (by omega) (by omega) (by simp [names,hk'])
  · sep_run
    exact take_append_drop_eq hk.le h.le

end GraphicMI.Ram.CentroidRoots.Columns
