module

public import GraphicMI.Ram.PriceBuildCore

/-! Extract the endpoint and shifted signed-cost columns needed by
the weighted union-find from the fields just produced. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow PriceColumns

variable {p : ℕ} (R : Rows p)

@[simp] theorem Rows.fields_length : R.fields.length = p*15 := by
  simp [Rows.fields]

theorem Rows.get {i j : ℕ} (hi : i < p) (hj : j < 15) :
    R.fields[i*15+j]'(by simp; omega) = (arcWords (R.row ⟨i,hi⟩))[j]'(by simp [hj]) := by
  have hi' : i < R.edges.length := by simpa
  have he : R.fields = arcListWords (R.edges.take i) ++
      (arcWords (R.row ⟨i,hi⟩) ++ arcListWords (R.edges.drop (i+1))) := by
    unfold Rows.fields
    conv_lhs => rw [← List.take_append_drop i R.edges,List.drop_eq_getElem_cons hi']
    rw [arcListWords_append,show R.edges[i] = _ from
      (show R.edges[i] = R.row ⟨i,hi⟩ by simp [Rows.edges])]
    rfl
  have hlen : (arcListWords (R.edges.take i)).length = i*15 := by simp [hi.le]
  simp only [he,List.getElem_append_right (by omega :
    (arcListWords (R.edges.take i)).length ≤ i*15+j),hlen,Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simp [hj])]

theorem shifted (U : ℕ) (z : ℤ) :
    U + signWord z*z.natAbs - (1-signWord z)*z.natAbs = ((U : ℤ)-z).toNat := by
  unfold signWord
  split <;> simp <;> omega

theorem shifted_bounds {w U : ℕ} {z : ℤ} (h : U+z.natAbs < 2^w) :
    U+signWord z*z.natAbs < 2^w ∧ signWord z*z.natAbs < 2^w ∧
    (1-signWord z)*z.natAbs < 2^w := by
  unfold signWord
  split <;> simp <;> omega

def Rows.weight (U : ℕ) (i : Fin p) := ((U : ℤ) - R.cost i).toNat

wram_def flatten (src,u,v,c,p,lim) {
  for i in 0 .. p {
    mem[u+i] := mem[src+i*15+2]
    mem[v+i] := mem[src+i*15+5]
    mem[c+i] := lim+mem[src+i*15+13]*mem[src+i*15+14]-(1-mem[src+i*15+13])*mem[src+i*15+14]
  }
  return 0
}

def Rows.flat (u v c U : ℕ) := Assn.list u (List.ofFn R.src) * Assn.list v (List.ofFn R.dst) *
  Assn.list c (List.ofFn (R.weight U))

def flatSpec (w U : ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [src,u,v,c,p,U] ∧ 15 < 2^w ∧ src+p*15 < 2^w⌝ *
    Assn.list src R.fields * Assn.free u p * Assn.free v p * Assn.free c p
  post _ args r := ⨆ (src : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [src,u,v,c,p,U] ∧ r = 0⌝ * Assn.list src R.fields *
    Assn.list u (List.ofFn R.src) * Assn.list v (List.ofFn R.dst) *
    Assn.list c (List.ofFn (R.weight U))

set_option maxHeartbeats 1800000 in
theorem flatten_meets {w f U : ℕ} {prog : Program}
    (hp : prog.procs[f]? = some flatten) (hb : ∀ i, U+(R.cost i).natAbs < 2^w) :
    Meets w prog f ((flatSpec R w U).withCost fun _ _ => 110*p+25) := by
  sep_enter with h15 hs'
  have hm := R.fields_length
  have hz : (List.ofFn (fun _ : Fin p => (0:ℕ))) = List.replicate p 0 := List.ofFn_const _ _
  sep_for fun i => ⟨[src,u,v,c,p,U,i],i ≤ p,95*(p-i)+6,
    [Assn.list src R.fields,Assn.list u (stage (fun _ => 0) R.src i),
     Assn.list v (stage (fun _ => 0) R.dst i),Assn.list c (stage (fun _ => 0) (R.weight U) i)]⟩
  · have h₂ := R.get hhi (by decide : 2 < 15)
    have h₅ := R.get hhi (by decide : 5 < 15)
    have hs := R.get hhi (by decide : 13 < 15)
    have ht := R.get hhi (by decide : 14 < 15)
    simp only [Rows.row,arc_record,List.getElem_cons_zero,List.getElem_cons_succ] at h₂ h₅ hs ht
    have ⟨hw,hw',hw''⟩ := shifted_bounds (hb ⟨i,hhi⟩)
    rw [← ht,← hs] at hw hw' hw''
    have h₁ := stage_len (fun _ => 0) R.src i
    have h₃ := stage_len (fun _ => 0) R.dst i
    have h₄ := stage_len (fun _ => 0) (R.weight U) i
    sep_run
    all_goals
      simp only [h₂,h₅,hs,ht,shifted]
      apply stage_set
  · simp only [stage_full]
    sep_run
  · simp only [stage_zero,hz,Assn.free]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))

end GraphicMI.Ram.PriceBuild
