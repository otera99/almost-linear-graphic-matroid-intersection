module

public import GraphicMI.Ram.WireRows

/-! Four consecutive scans turn the two entry columns, exit column and
parent column of a gate layout into exactly its connector arcs. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep GateOrder

wram_def wireArcs (scan : ℕ) (dst,off,rev,m,o,g,M,s,t,u,v) {
  a := 1 + m
  b := 1 + (m + o)
  k := 1 + m + o + g
  dst := scan(dst,s,m,off,rev,1,b,M)
  dst := scan(dst,t,m,off,rev,1,b,M)
  dst := scan(dst,u,g,off,rev,k,a,M)
  dst := scan(dst,v,g,off,rev,k,b,M)
  return dst
}

variable {m o g : ℕ}

def wireSpec (m o g w : ℕ) : Spec (Bool × Wiring m o g) where
  pre := fun (rev,W) args =>
    ⨆ (dst : ℕ) (off : ℕ) (M : ℕ) (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,M,s,t,u,v] ∧
      dst+((m+m)+(g+g))*15 < 2^w ∧ off+1+m+o+g+g < 2^w⌝ *
    Assn.list s ((W.starts false).map optIndex) * Assn.list t ((W.starts true).map optIndex) *
    Assn.list u (W.exits.map optIndex) * Assn.list v (W.parents.map optIndex) *
    Assn.free dst (((m+m)+(g+g))*15)
  post := fun (rev,W) args r =>
    ⨆ (dst : ℕ) (off : ℕ) (M : ℕ) (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,M,s,t,u,v] ∧ r = dst+((m+m)+(g+g))*15⌝ *
    Assn.list s ((W.starts false).map optIndex) * Assn.list t ((W.starts true).map optIndex) *
    Assn.list u (W.exits.map optIndex) * Assn.list v (W.parents.map optIndex) *
    Assn.list dst (arcListWords (W.wireRows off rev M))

set_option maxHeartbeats 1000000 in
theorem wireArcs_meets {p : Program} {w f scan one wr : ℕ}
    (hp : p.procs[f]? = some (wireArcs scan))
    (hs : p.procs[scan]? = some (linkArcs one))
    (ho : p.procs[one]? = some (writeLink wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((wireSpec m o g w).withCost fun _ _ => 280*(m+g)+180) := by
  have hscan := linkArcs_meets (w := w) hs ho hr
  sep_enter ⟨rev,W⟩ with hd hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := W.ranges hw
  simp only [gateBase,outputBase] at h₁ h₂ h₃ h₄
  have h₅ := W.starts_length false
  have h₆ := W.starts_length true
  have h₇ := W.exits_length
  have h₈ := W.parents_length
  sep_apply split_arcs dst (m+m) (g+g)
  sep_apply split_arcs dst m m
  sep_apply split_arcs (dst+(m+m)*15) g g
  iterate 3 sep_step
  subst_vars
  sep_step from (rev,W.starts false)
  sep_step from (rev,W.starts true)
  sep_step from (rev,W.exits)
  sep_step from (rev,W.parents)
  have hj := W.join off rev M dst
  unfold links gateBase outputBase upperBase at hj
  sep_apply hj
  sep_run

end GraphicMI.Ram
