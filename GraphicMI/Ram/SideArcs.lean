module

public import GraphicMI.Ram.WireArcs

/-! A single word-RAM procedure for a side of either reduction. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep GateOrder

wram_def sideArcs (core wire : ℕ) (dst,off,rev,m,o,g,d,M,s,t,u,v) {
  dst := core(dst,off,rev,m,o,g,d)
  dst := wire(dst,off,rev,m,o,g,M,s,t,u,v)
  return dst
}

def sideLen (m o g : ℕ) := (o+g)+((m+m)+(g+g))

variable {m o g : ℕ}

def Wiring.rows (W : Wiring m o g) (d M off : ℕ) (rev : Bool) :=
  sections m o g d M off rev W.entry W.exit W.up

@[simp] theorem Wiring.rows_length (W : Wiring m o g) (d M off : ℕ) (rev : Bool) :
    (W.rows d M off rev).length = sideLen m o g := by
  rw [rows,W.parts,List.length_append,length_coreRows,W.length_wire]
  rfl

theorem Wiring.attach (W : Wiring m o g) (d M off : ℕ) (rev : Bool) (a : ℕ) :
    Assn.list a (arcListWords (coreRows m o g d off rev)) *
      Assn.list (a+(o+g)*15) (arcListWords (W.wireRows off rev M)) =
      Assn.list a (arcListWords (W.rows d M off rev)) := by
  rw [rows,W.parts,← join_arcs,length_coreRows]

def sideSpec (m o g w : ℕ) : Spec (Bool × Wiring m o g) where
  pre := fun (rev,W) args =>
    ⨆ (dst : ℕ) (off : ℕ) (d : ℕ) (M : ℕ) (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,d,M,s,t,u,v] ∧
      dst+sideLen m o g*15 < 2^w ∧ off+1+m+o+g+g < 2^w⌝ *
    Assn.list s ((W.starts false).map optIndex) * Assn.list t ((W.starts true).map optIndex) *
    Assn.list u (W.exits.map optIndex) * Assn.list v (W.parents.map optIndex) *
    Assn.free dst (sideLen m o g*15)
  post := fun (rev,W) args r =>
    ⨆ (dst : ℕ) (off : ℕ) (d : ℕ) (M : ℕ) (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,d,M,s,t,u,v] ∧ r = dst+sideLen m o g*15⌝ *
    Assn.list s ((W.starts false).map optIndex) * Assn.list t ((W.starts true).map optIndex) *
    Assn.list u (W.exits.map optIndex) * Assn.list v (W.parents.map optIndex) *
    Assn.list dst (arcListWords (W.rows d M off rev))

theorem sideArcs_meets {p : Program} {w f core wire plain scan one wr : ℕ}
    (hp : p.procs[f]? = some (sideArcs core wire))
    (hc : p.procs[core]? = some (coreArcs plain))
    (hw : p.procs[wire]? = some (wireArcs scan))
    (ha : p.procs[plain]? = some (plainArcs wr))
    (hs : p.procs[scan]? = some (linkArcs one))
    (ho : p.procs[one]? = some (writeLink wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((sideSpec m o g w).withCost fun _ _ => 150*sideLen m o g+340) := by
  have hcore := coreArcs_meets (w := w) hc ha hr
  have hwire := wireArcs_meets (w := w) (m := m) (o := o) (g := g) hw hs ho hr
  sep_enter ⟨rev,W⟩ with hd hlim
  unfold sideLen at hd ⊢
  sep_apply split_arcs dst (o+g) ((m+m)+(g+g))
  sep_step from (rev,o,g)
  sep_step from (rev,W)
  sep_apply W.attach d M off rev dst
  sep_run
  unfold sideLen
  omega

end GraphicMI.Ram
