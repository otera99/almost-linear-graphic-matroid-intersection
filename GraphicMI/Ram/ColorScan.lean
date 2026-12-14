module

public import GraphicMI.Ram.ColorLabels

/-! Locate an omitted edge and construct both colored endpoint columns. -/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open LGraph ColorPublisher WordRAM WordRAM.Sep WordRAM.Std

variable {n m k w f : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    {p : Program} (B : G.Blocks k S) (e : Fin m)

def find : ℕ → ℕ
  | 0 => m
  | i+1 => if hi : i < m then
      if atRow B k ⟨i,hi⟩ = 0 then i else find i
    else find i

theorem find_step (i : Fin m) : find B (i.val+1) =
    if atRow B k i = 0 then i.val else find B i.val := by
  rw [find,dite_eq_left i.isLt]

theorem find_spec (i : ℕ) (hi : i ≤ m) :
    (∃ e : Fin m, find B i = e.val ∧ e ∉ S) ∨ (∀ e : Fin m, e.val < i → e ∈ S) := by
  induction i with
  | zero => exact .inr (by simp)
  | succ i ih =>
    let j : Fin m := ⟨i,hi⟩
    rw [show find B (i+1) = if atRow B k j = 0 then i else find B i from find_step B j]
    by_cases hj : j ∈ S
    · rw [ite_eq_right (mt (absent B j).mp (not_not.mpr hj))]
      rcases ih (by omega) with h | h
      · exact .inl h
      refine .inr fun e he => ?_
      by_cases he' : e.val = i
      · exact (show e = j from Fin.ext he') ▸ hj
      exact h e (by omega)
    · exact .inl ⟨j,ite_eq_left ((absent B j).mpr hj),hj⟩

theorem finds (hs : S.card < m) : ∃ e : Fin m, find B m = e.val ∧ e ∉ S := by
  refine (find_spec B m le_rfl).resolve_right fun h => ?_
  have hu : Finset.univ ⊆ S := fun e _ => h e e.isLt
  have := Finset.card_le_card hu
  simp at this
  omega

theorem color_get (i : Fin m) : (colors B)[i.val]'(by simp) = atRow B k i := by simp [colors]

wram_def scan (m,c) {
  z := m
  for i in 0 .. m {
    if mem[c+i] == 0 {
      z := i
    }
  }
  return z
}

def scanSpec : Spec Unit where
  pre _ args := ⨆ c : ℕ, ⌜args = [m,c]⌝ * Assn.list c (colors B)
  post _ args z := ⨆ c : ℕ, ⌜args = [m,c] ∧ z = find B m⌝ * Assn.list c (colors B)

theorem scan_meets (hp : p.procs[f]? = some scan) (hw : 1 < 2^w) :
    Meets w p f ((scanSpec B).withCost fun _ _ => 30*m+20) := by
  have hl := colors_length B
  sep_enter ghost
  sep_step
  sep_for (fun i => ⟨[m,c,find B i,i],i ≤ m,20*(m-i)+5,[Assn.list c (colors B)]⟩)
  · let j : Fin m := ⟨i,hhi⟩
    have hv : (colors B)[i]'(by omega) = atRow B k j := color_get B j
    have hn : find B (i+1) = if atRow B k j = 0 then i else find B i := find_step B j
    sep_step
    · rw [ite_eq_left (show atRow B k j = 0 by omega)] at hn
      sep_run
    · rw [ite_eq_right (show atRow B k j ≠ 0 by omega)] at hn
      sep_run
  · sep_run

wram_def paint (n,m,x,a,c,out) {
  for i in 0 .. m {
    y := mem[a+i]
    b := mem[c+i]
    if b {
      if x == y {
        mem[out+i] := 0
      } else {
        mem[out+i] := n*(b-1)+y+1
      }
    } else {
      mem[out+i] := 0
    }
  }
  return 0
}

variable (a : Fin m → Fin n)
def paintSpec : Spec Unit where
  pre _ args := ⨆ (z : ℕ) (c : ℕ) (out : ℕ),
    ⌜args = [n,m,(G.src e).val,z,c,out]⌝ *
      Assn.list z (Flood.column a) * Assn.list c (colors B) * Assn.free out m
  post _ args v := ⨆ (z : ℕ) (c : ℕ) (out : ℕ),
    ⌜args = [n,m,(G.src e).val,z,c,out] ∧ v = 0⌝ *
      Assn.list z (Flood.column a) * Assn.list c (colors B) * Assn.list out (List.ofFn (value B e a))

set_option maxHeartbeats 1300000 in
theorem paint_meets (hp : p.procs[f]? = some paint) (hw : n*k+n+1 < 2^w) :
    Meets w p f ((paintSpec B e a).withCost fun _ _ => 80*m+20) := by
  have hl := colors_length B
  have ha := Flood.column_length a
  let ys := List.ofFn (value B e a)
  let xs := List.replicate m 0
  have hy : ys.length = m := List.length_ofFn
  have hx : xs.length = m := List.length_replicate
  sep_enter ghost
  have hg : Assn.free out m = Assn.list out xs := rfl
  sep_apply hg
  sep_for (fun i (v : ℕ × ℕ) => ⟨[n,m,(G.src e).val,z,c,out,i,v.1,v.2],
    i ≤ m,70*(m-i)+5,[Assn.list z (Flood.column a),Assn.list c (colors B),
      Assn.list out (ys.take i ++ xs.drop i)]⟩) with ⟨y₀,b₀⟩
  · let j : Fin m := ⟨i,hhi⟩
    have hv : (colors B)[i]'(by omega) = atRow B k j := color_get B j
    have hg : (Flood.column a)[i]'(by omega) = (a j).val := Flood.column_get a j
    have hu : ys[i]'(by omega) = label n (G.src e).val (atRow B k j) (a j).val := by
      simp only [ys,List.getElem_ofFn,value]; rfl
    have hc : n*(atRow B k j - 1) ≤ n*k :=
      Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (range B j))
    iterate 3 sep_step
    · have hb : atRow B k j ≠ 0 := by omega
      have hq : n*(b-1)+y+1 < 2^w := by
        rw [show b = atRow B k j by omega]
        omega
      sep_step
      · sep_run
        refine set_take_append_drop (by omega) (by omega) ?_
        rw [hu,label,ite_eq_left (Or.inr (by omega))]
      · sep_run
        refine set_take_append_drop (by omega) (by omega) ?_
        rw [hu,label,ite_eq_right (not_or.mpr ⟨hb,by omega⟩)]
        rw [show b = atRow B k j by omega,show y = (a j).val by omega]
    · sep_run
      refine set_take_append_drop (by omega) (by omega) ?_
      rw [hu,label,ite_eq_left (Or.inl (by omega))]
  · sep_run
    exact take_append_drop_eq hy.le hx.le

end GraphicMI.Ram.ColorPath
