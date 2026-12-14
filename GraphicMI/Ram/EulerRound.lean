module

public import GraphicMI.Ram.EulerCursor

/-! In-place rounding by one of the two complementary Euler halves. -/

@[expose] public section
namespace GraphicMI.Ram.Euler
open WordRAM WordRAM.Sep WordRAM.Std MaxFlow.Euler MaxFlow.Euler.Indexed

variable {V A : Type*} {n m w : ℕ} (ev : V ≃ Fin n) (ea : A ≃ Fin m)
  (tail head : A → V) (g : A → ℕ) (b : Fin 2)

def halve := get ea (half ev ea tail head g b)

theorem halve_eq (a : A) :
    halve ev ea tail head g b a =
      let y := rounded g (get ea (flags ev ea tail head g)) a
      if b = 0 then y else g a - y := by
  simp [halve,Indexed.get,half]

theorem halve_le (a : A) : halve ev ea tail head g b a ≤ g a := by
  rw [halve_eq]
  dsimp only
  split
  · unfold rounded; split <;> omega
  · exact Nat.sub_le _ _

theorem rounding (x : ℕ) (z : Option Bool) :
    let v := if encode z = 1 then 1 else 0
    let y := x/2 + v*(x%2)
    v*(x%2) ≤ 1 ∧ y ≤ x ∧ (1-b.val)*y ≤ x ∧ b.val*(x-y) ≤ x ∧
      (1-b.val)*y+b.val*(x-y) =
        (if b = 0 then (if z = some false then x/2+x%2 else x/2)
        else x-(if z = some false then x/2+x%2 else x/2)) := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rcases z with _ | (_|_) <;> simp [encode] <;> omega

def mixed (i : ℕ) := (table ea (halve ev ea tail head g b)).take i ++ (table ea g).drop i

@[simp] theorem mixed_length (i : ℕ) : (mixed ev ea tail head g b i).length = m := by
  simp [mixed]; omega

theorem mixed_get {i : ℕ} (hi : i < m) :
    (mixed ev ea tail head g b i)[i]'(by simp [hi]) = g (ea.symm ⟨i,hi⟩) := by
  unfold mixed
  erw [List.getElem_append_right (by simp)]
  simp [table,hi.le]

theorem row (hg : ∀ a, g a < 2^w) (hw : 2 < 2^w) {i : ℕ} (hi : i < m) :
    let xs := mixed ev ea tail head g b i
    let mk := marks ea (get ea (flags ev ea tail head g))
    let x := xs[i]'(by simp [xs,hi])
    let v := if mk[i]'(by simp [mk,hi]) = 1 then 1 else 0
    let y := x/2+v*(x%2)
    let out := (1-b.val)*y+b.val*(x-y)
    v*(x%2) < 2^w ∧ y < 2^w ∧ (1-b.val)*y < 2^w ∧ b.val*(x-y) < 2^w ∧ out < 2^w ∧
    xs.set i out = mixed ev ea tail head g b (i+1) := by
  let a := ea.symm ⟨i,hi⟩
  let z := get ea (flags ev ea tail head g)
  dsimp only
  rw [mixed_get _ _ _ _ _ _ hi]
  have hm : (marks ea z)[i]'(by simp [hi]) = encode (z a) := by simp [marks,table,a]
  rw [hm]
  obtain ⟨h1,h2,h3,h4,h5⟩ := rounding b (g a) (z a)
  have h6 : (if b = 0 then (if z a = some false then g a/2+g a%2 else g a/2)
        else g a-(if z a = some false then g a/2+g a%2 else g a/2)) =
      halve ev ea tail head g b a := (halve_eq ..).symm
  have hx := hg a
  have hz := halve_le ev ea tail head g b a
  rw [h5,h6]
  refine ⟨h1.trans_lt (by omega),h2.trans_lt hx,h3.trans_lt hx,h4.trans_lt hx,hz.trans_lt hx,?_⟩
  exact set_take_append_drop (by simp [hi]) (by simp) (by simp [table,a])

wram_def round (m,flow,mk,coin) {
  for i in 0 .. m {
    x := mem[flow+i]
    y := x/2+(mem[mk+i]==1)*(x%2)
    mem[flow+i] := (1-coin)*y+coin*(x-y)
  }
  return 0
}

def roundSpec : Spec Unit where
  pre _ args := ⨆ (flow : ℕ) (mk : ℕ),
    ⌜args = [m,flow,mk,b.val]⌝ *
      Assn.list flow (table ea g) * Assn.list mk (marks ea (get ea (flags ev ea tail head g)))
  post _ args r := ⨆ (flow : ℕ) (mk : ℕ),
    ⌜args = [m,flow,mk,b.val] ∧ r=0⌝ *
      Assn.list flow (table ea (halve ev ea tail head g b)) *
      Assn.list mk (marks ea (get ea (flags ev ea tail head g)))

theorem round_meets {p : Program} {f : ℕ} (hp : p.procs[f]? = some round)
    (hw : 2 < 2^w) (hg : ∀ a, g a < 2^w) :
    Meets w p f ((roundSpec ev ea tail head g b).withCost fun _ _ => 70*m+20) := by
  have hl := marks_length ea (get ea (flags ev ea tail head g))
  sep_enter
  sep_for (fun i (u : ℕ × ℕ) =>
    ⟨[m,flow,mk,b.val,i,u.1,u.2],i ≤ m,60*(m-i)+4,
      [Assn.list flow (mixed ev ea tail head g b i),
       Assn.list mk (marks ea (get ea (flags ev ea tail head g)))]⟩) with ⟨x₀,y₀⟩
  · have hm := mixed_length ev ea tail head g b i
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := row ev ea tail head g b hg hw hhi
    sep_run
  · have h : mixed ev ea tail head g b m = table ea (halve ev ea tail head g b) :=
      take_append_drop_eq (by simp) (by simp)
    sep_run

end GraphicMI.Ram.Euler
