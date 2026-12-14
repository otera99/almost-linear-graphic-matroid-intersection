module

public import GraphicMI.Ram.PlainArcs
public import GraphicMI.Ram.WriteLink

/-! Scan the parent, exit, or entry array. Reserve exactly one arc per
position, including missing links. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

wram_def linkArcs (one : ℕ) (dst,src,n,off,rev,a,b,c) {
  for i in 0 .. n {
    dst := one(dst,off,rev,a,b,c,mem[src+i])
    a := a+1
  }
  return dst
}

def linkRow (xs : List (Option ℕ)) (off : ℕ) (rev : Bool) (a b c : ℕ) (i : Fin xs.length) :=
  GateOrder.link off rev (a+i.val) b c xs[i]

def linksSpec (w : ℕ) : Spec (Bool × List (Option ℕ)) where
  pre := fun (rev,xs) args =>
    ⨆ (dst : ℕ) (src : ℕ) (off : ℕ) (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [dst,src,xs.length,off,rev.toNat,a,b,c] ∧ 1 < 2^w ∧ dst+xs.length*15 < 2^w ∧
      off+a+xs.length < 2^w ∧ (∀ x ∈ xs, off+b+optIndex x < 2^w)⌝ *
    Assn.list src (xs.map optIndex) * Assn.free dst (xs.length*15)
  post := fun (rev,xs) args r =>
    ⨆ (dst : ℕ) (src : ℕ) (off : ℕ) (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [dst,src,xs.length,off,rev.toNat,a,b,c] ∧ r = dst+xs.length*15⌝ *
    Assn.list src (xs.map optIndex) * Assn.list dst (arcListWords (List.ofFn (linkRow xs off rev a b c)))

theorem linkArcs_meets {p : Program} {w f one wr : ℕ}
    (hp : p.procs[f]? = some (linkArcs one)) (ho : p.procs[one]? = some (writeLink wr))
    (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((linksSpec w).withCost fun t _ => 140*t.2.length+20) := by
  have hone := writeLink_meets (w := w) ho hr
  sep_enter ⟨rev,xs⟩ with hw hdst ha hb
  sep_for fun i => ⟨[dst+i*15,src,xs.length,off,rev.toNat,a+i,b,c,i], i ≤ xs.length,
    130*(xs.length-i)+6, [Assn.list src (xs.map optIndex),
    Assn.list dst (arcListWords ((List.ofFn (linkRow xs off rev a b c)).take i)),
    Assn.free (dst+i*15) ((xs.length-i)*15)]⟩
  · have hb' := hb _ (List.getElem_mem hhi)
    have hj : (xs.map optIndex)[i]'(by simpa) = optIndex xs[i] := List.getElem_map optIndex
    sep_apply arc_open dst hhi
    sep_step from (rev,xs[i])
    have hclose := arc_close dst (linkRow xs off rev a b c) hhi
    unfold linkRow at hclose
    sep_apply hclose
    sep_run
  · simp only [List.take_of_length_le
      (show (List.ofFn (linkRow xs off rev a b c)).length ≤ xs.length by simp)]
    sep_run
  · simp [arcListWords]
    exact Assn.credits_le_gc (by omega)

end GraphicMI.Ram
