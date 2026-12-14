module

public import GraphicMI.Ram.LabelArcs
public import GraphicMI.Ram.CoreArcs

/-! Write the last block of unit-capacity labelled arcs and close the
circulation by one return arc from the right sink. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

structure CostBuffer (m : ℕ) where
  z : Fin m → ℤ
  s : ℕ
  t : ℕ

variable {m : ℕ}

def CostBuffer.mem (C : CostBuffer m) :=
  Assn.list C.s (Perturb.signs C.z) * Assn.list C.t (Perturb.mags C.z)

def CostBuffer.labels (C : CostBuffer m) (a b : ℕ) := List.ofFn (labelRow a b C.z)

@[simp] theorem CostBuffer.len (C : CostBuffer m) (a b : ℕ) :
    (C.labels a b).length = m := List.length_ofFn

def CostBuffer.lastRows (C : CostBuffer m) (a b v M : ℕ) :=
  C.labels a b ++ [arcRow b v M 0]

@[simp] theorem CostBuffer.lastLen (C : CostBuffer m) (a b v M : ℕ) :
    (C.lastRows a b v M).length = m+1 := by simp [lastRows]

@[simp] theorem arcListWords_one (e : Edge) : arcListWords [e] = arcWords e := by
  simp [arcListWords]

theorem last_join (C : CostBuffer m) (dst a b v M : ℕ) :
    Assn.list dst (arcListWords (List.ofFn (labelRow a b C.z))) *
    Assn.list (dst+m*15) (arcWords (arcRow b v M 0)) =
    Assn.list dst (arcListWords (C.lastRows a b v M)) := by
  rw [CostBuffer.lastRows,← join_arcs,arcListWords_one,CostBuffer.len]
  rfl

wram_def lastArcs (labels wr : ℕ) (dst,m,a,b,s,t,v,M) {
  dst := labels(dst,m,a,b,s,t)
  dst := wr(dst,b,v,M,0,0)
  return dst
}

def lastSpec (m w : ℕ) : Spec (CostBuffer m) where
  pre C args := ⨆ (dst : ℕ) (a : ℕ) (b : ℕ) (v : ℕ) (M : ℕ),
    ⌜args = [dst,m,a,b,C.s,C.t,v,M] ∧ dst+(m+1)*15 < 2^w ∧
      a+m < 2^w ∧ b+1+m < 2^w⌝ * C.mem * Assn.free dst ((m+1)*15)
  post C args r := ⨆ (dst : ℕ) (a : ℕ) (b : ℕ) (v : ℕ) (M : ℕ),
    ⌜args = [dst,m,a,b,C.s,C.t,v,M] ∧ r = dst+(m+1)*15⌝ *
      C.mem * Assn.list dst (arcListWords (C.lastRows a b v M))

theorem lastArcs_meets {p : Program} {w f labels wr : ℕ}
    (hp : p.procs[f]? = some (lastArcs labels wr))
    (hl : p.procs[labels]? = some (labelArcs wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((lastSpec m w).withCost fun _ _ => 100*m+110) := by
  have hlab := labelArcs_meets (n := m) (w := w) hl hr
  have hwr := writeArc_meets (w := w) hr
  have hz : signWord 0 = 0 := rfl
  have hz' : (0:ℤ).natAbs = 0 := rfl
  sep_enter C with hd ha hb
  sep_apply CostBuffer.mem.eq_def C
  sep_apply split_arcs dst m 1
  sep_step from C.z
  sep_step from (0:ℤ)
  sep_apply last_join C dst a b v M
  sep_apply (CostBuffer.mem.eq_def C).symm
  sep_run

end GraphicMI.Ram
