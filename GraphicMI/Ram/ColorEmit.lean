module

public import GraphicMI.Ram.ColorDense
public import GraphicMI.Ram.DenseData

/-! An endpoint bitmap represents the witness even for huge raw vertex IDs. -/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open LGraph Density WordRAM WordRAM.Sep WordRAM.Std

variable {n m k w f : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    {p : Program} (B : G.Blocks k S) (e : Fin m)

def bitmap (G : LGraph (Fin n) (Fin m)) (U : Finset (Fin n)) : List ℕ :=
  List.ofFn fun i => if ends G i ∈ U then 1 else 0

@[simp] theorem bitmap_length (U : Finset (Fin n)) : (bitmap G U).length = m+m :=
  List.length_ofFn

def decoded (G : LGraph (Fin n) (Fin m)) (xs : List ℕ) :=
  (Finset.univ.filter fun i : Fin (m+m) => xs[i.val]? = some 1).image (ends G)

theorem decode (U : Finset (Fin n)) (hs : ∀ u ∈ U, ∃ i, ends G i = u) :
    decoded G (bitmap G U) = U := by
  have he (i : Fin (m+m)) : (bitmap G U)[i.val]? = some 1 ↔ ends G i ∈ U := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp [bitmap]
  ext u
  simp only [decoded,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,he]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact h
  intro hu
  obtain ⟨i,rfl⟩ := hs u hu
  exact ⟨i,hu,rfl⟩

wram_def emit (l,z,t,out) {
  for i in 0 .. l {
    x := mem[z+i]
    if mem[t+x] {
      mem[out+i] := 1
    } else {
      mem[out+i] := 0
    }
  }
  return 0
}

noncomputable def emitSpec : Spec Unit where
  pre _ args := ⨆ (z : ℕ) (t : ℕ) (out : ℕ), ⌜args = [m+m,z,t,out]⌝ *
    Assn.list z (Flood.column (ends G)) * Assn.list t (List.ofFn (height B e)) *
    Assn.free out (m+m)
  post _ args ret := ⨆ (z : ℕ) (t : ℕ) (out : ℕ), ⌜args = [m+m,z,t,out] ∧ ret = 0⌝ *
    Assn.list out (bitmap G (witness B e))

theorem emit_at (i : Fin (m+m)) :
    let x := (Flood.column (ends G))[i.val]'(by simp)
    x < (List.ofFn (height B e)).length ∧
    (bitmap G (witness B e))[i.val]'(by simp) =
      if 0 < (List.ofFn (height B e)).getD x 0 then 1 else 0 := by
  dsimp only
  rw [Flood.column_get,List.getD_eq_getElem _ _ (by simp)]
  simp [bitmap]

theorem emit_meets (hp : p.procs[f]? = some emit) (hw : 1 < 2^w) :
    Meets w p f ((emitSpec B e).withCost fun _ _ => 90*m+20) := by
  have hl := Flood.column_length (ends G)
  have hb := bitmap_length (G := G) (witness B e)
  have hx := List.length_replicate (n := m+m) (a := (0:ℕ))
  let ys := bitmap G (witness B e)
  have hy : ys.length = m+m := hb
  sep_enter ghost
  have hf : Assn.free out (m+m) = Assn.list out (List.replicate (m+m) 0) := rfl
  sep_apply hf
  sep_for (fun i (x : ℕ) => ⟨[m+m,z,t,out,i,x],i ≤ m+m,35*(m+m-i)+6,
    [Assn.list z (Flood.column (ends G)),Assn.list t (List.ofFn (height B e)),
     Assn.list out (ys.take i ++ (List.replicate (m+m) 0).drop i)]⟩) with x₀
  · obtain ⟨hv,he⟩ := emit_at B e ⟨i,hhi⟩
    dsimp only at hv he
    rw [List.getD_eq_getElem _ _ hv] at he
    sep_step
    subst x
    split at he <;> sep_run
    all_goals exact set_take_append_drop (by omega) (by omega) he
  · sep_run
    exact take_append_drop_eq hb.le hx.le

end GraphicMI.Ram.ColorPath
