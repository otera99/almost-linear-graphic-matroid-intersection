module

public import GraphicMI.Ram.DifferenceFind

/-! Normalize every stored difference at the super-source. -/

@[expose] public section

namespace GraphicMI.Ram.Difference
open WordRAM WordRAM.Sep WordRAM.Std

variable {n : ℕ} (L : Labels) (o : Fin n) (S : ℕ → ℕ)

def values (L : Labels) (n : ℕ) := List.ofFn fun i : Fin n => L.D i

@[simp] theorem values_length : (values L n).length = n := List.length_ofFn

wram_def emit (findP : ℕ) (a,b,n,lim,origin,out) {
  r := findP(a,b,lim,origin,1)
  for i in 0 .. n {
    x := findP(a,b,lim,i,1)
    mem[out+i] := x-r
  }
  return n
}

def emitSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (b : ℕ) (out : ℕ),
    ⌜args = [a,b,n,L.U,o.val,out]⌝ * forest L n a b S * Assn.list out (List.replicate n 0)
  post _ args v := ⨆ (a : ℕ) (b : ℕ) (out : ℕ),
    ⌜args = [a,b,n,L.U,o.val,out] ∧ v = n⌝ * Assn.list out (values L n)

def emitCost (n : ℕ) := (n+1)*(findCost n+40)

theorem emit_meets {w : ℕ} {p : Program} {f findP : ℕ}
    (hw : 1 < 2^w) (hU : 4*L.U < 2^w) (ho : L.D o = 0) (hS : ∀ i < n, S i = S o)
    (hp : p.procs[f]? = some (emit findP)) (hf : p.procs[findP]? = some find) :
    Meets w p f ((emitSpec L o S).withCost fun _ _ => emitCost n) := by
  have hfind := find_meets L n hw hU hf
  have hlen := values_length (n := n) L
  have hs : (List.replicate n (0 : ℕ)).length = n := List.length_replicate
  sep_enter
  sep_step
  simp only [Nat.one_ne_zero,ite_false] at hr
  subst r
  sep_for (fun i (x : ℕ) =>
    ⟨[a,b,n,L.U,o.val,out,L.diff o (S o),i,x], i ≤ n, (n-i)*(findCost n+28)+5,
      [forest L n a b S,Assn.list out ((values L n).take i ++ (List.replicate n 0).drop i)]⟩)
    with x
  · have hd : L.diff i (S i) - L.diff o (S o) = L.D i := by
      rw [hS i hhi]
      have := L.le (S o)
      unfold Labels.diff
      omega
    sep_step
    simp only [Nat.one_ne_zero,ite_false] at hx_1
    subst x_1
    sep_run
    apply set_take_append_drop (by omega) (by omega)
    simp [values,hd]
  · sep_run
  · simp only [emitCost,Nat.sub_zero]
    push_cast
    wr_nlinarith

end GraphicMI.Ram.Difference
