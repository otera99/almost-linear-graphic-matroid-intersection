module

public import GraphicMI.Ram.FreshOutput

/-! Scatter one indexed forest onto a zero-based array of edge labels.
The chosen color and the initial contents are arbitrary. -/

@[expose] public section

namespace GraphicMI.Ram.ColorPublisher

open WordRAM WordRAM.Sep Fresh.Driver

variable {m n w u : ℕ} {p : Program} (f : Fin n ↪ Fin m)
    (g : Fin m → ℕ) (z : ℕ)

def paint (S : Finset (Fin m)) (e : Fin m) := if e ∈ S then z else g e
def seen (n i : ℕ) := Finset.univ.filter fun j : Fin n => j.val < i
def partialRow (i : ℕ) := List.ofFn (paint g z ((seen n i).map f))

@[simp] theorem partial_length (i : ℕ) : (partialRow f g z i).length = m := List.length_ofFn

@[simp] theorem partial_zero : partialRow f g z 0 = List.ofFn g := by
  simp [partialRow,seen]
  funext i
  simp [paint]

theorem partial_end (S : Finset (Fin m)) (h : Finset.univ.map f = S) :
    partialRow f g z n = List.ofFn (paint g z S) := by
  have he : seen n n = Finset.univ := by ext; simp [seen]
  rw [partialRow,he,h]

theorem row_set (i : ℕ) (hi : i < n) :
    (partialRow f g z i).set ((Child.data (Fin.val ∘ f))[i]'(by simp [hi])) z =
      partialRow f g z (i+1) := by
  let e : Fin n := ⟨i,hi⟩
  have he : seen n (i+1) = insert e (seen n i) := by
    ext j
    simp only [seen,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,e]
    omega
  simp only [Child.data,List.getElem_ofFn,Function.comp_apply]
  change (partialRow f g z i).set (f e).val z = _
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have hlt : j < m := by simpa using hj
  simp only [List.getElem_set,partialRow,List.getElem_ofFn,paint,he,Finset.map_insert,Finset.mem_insert]
  by_cases h : (f e).val = j
  · subst j
    simp
  · have hne : (⟨j,hlt⟩ : Fin m) ≠ f e := fun he => h (congrArg Fin.val he.symm)
    simp [h,hne]

wram_def row (d,out,z) {
  n := mem[d]
  x := mem[d+1]
  for i in 0 .. n {
    j := mem[x+i]
    mem[out+j] := z
  }
  return 0
}

def rowSpec (m : ℕ) : Spec ((Fin m → ℕ) × Finset (Fin m)) where
  pre a args := ⨆ (d : ℕ) (out : ℕ) (z : ℕ), ⌜args = [d,out,z]⌝ *
    record Fin.val d a.2 * Assn.list out (List.ofFn a.1)
  post a args v := ⨆ (d : ℕ) (out : ℕ) (z : ℕ), ⌜args = [d,out,z] ∧ v = 0⌝ *
    Assn.list out (List.ofFn (paint a.1 z a.2))

set_option maxHeartbeats 1300000 in
theorem row_meets (hw : 1 < 2^w) (hp : p.procs[u]? = some row) :
    Meets w p u ((rowSpec m).withCost fun a _ => 40*a.2.card+40) := by
  sep_enter ⟨g,S⟩
  sep_apply (record.eq_def Fin.val d S)
  have hc : S.card = m_1 := by rw [← h]; simp
  iterate 2 sep_step
  sep_for (fun i (j : ℕ) => ⟨[d,out,z,m_1,x,i,j],i ≤ m_1,30*(m_1-i)+5,
    [Assn.list x (Child.data (Fin.val ∘ f)),Assn.list out (partialRow f g z i)]⟩) with j
  · have hj : (Child.data (Fin.val ∘ f))[i]'(by simp [hhi]) < m := by
      simp [Child.data]
    have he := row_set f g z i hhi
    have hn := partial_length f g z i
    have hd := Child.data_length (Fin.val ∘ f)
    sep_run
  · have he := partial_end f g z S (by assumption)
    sep_run

end GraphicMI.Ram.ColorPublisher
