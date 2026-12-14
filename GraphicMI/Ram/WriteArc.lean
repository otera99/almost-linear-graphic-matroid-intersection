module

public import GraphicMI.Ram.GateOrder

/-! Emit a numbered arc directly in the host record layout. The zero
cells representing raw tags, missing signs and the lower bound are
already present in a fresh output segment. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

def arcWords (e : Edge) := Field.rows (edgeFields e)

def arcListWords (es : List Edge) := es.flatMap arcWords

@[simp] theorem arcWords_length (e : Edge) : (arcWords e).length = 15 := by
  rw [arcWords,Field.rows_length]
  rfl

@[simp] theorem arcListWords_length (es : List Edge) : (arcListWords es).length = es.length * 15 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (arcWords a ++ arcListWords es).length = _
    rw [List.length_append,arcWords_length,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem arcListWords_append (es fs : List Edge) : arcListWords (es ++ fs) = arcListWords es ++ arcListWords fs :=
  List.flatMap_append

theorem arc_record (u v c : ℕ) (z : ℤ) :
    arcWords (arcRow u v c z) =
      [0,0,u,0,0,v,1,0,0,1,0,c,1,signWord z,z.natAbs] := by
  simp [arcWords,Field.rows,edgeFields,arcRow,Field.record,Field.code,Field.val,
    show ∀ n : ℕ, signWord (n : ℤ) = 0 by intro n; simp [signWord],
    show signWord 0 = 0 by rfl]

wram_def writeArc (dst,u,v,c,s,x) {
  mem[dst+2] := u
  mem[dst+5] := v
  mem[dst+6] := 1
  mem[dst+9] := 1
  mem[dst+11] := c
  mem[dst+12] := 1
  mem[dst+13] := s
  mem[dst+14] := x
  return dst+15
}

def writeArcSpec (w : ℕ) : Spec ℤ where
  pre z args := ⨆ (dst : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [dst,u,v,c,signWord z,z.natAbs] ∧ dst + 15 < 2^w⌝ * Assn.free dst 15
  post z args r := ⨆ (dst : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [dst,u,v,c,signWord z,z.natAbs] ∧ r = dst+15⌝ *
      Assn.list dst (arcWords (arcRow u v c z))

theorem writeArc_meets {w f : ℕ} {p : Program} (hp : p.procs[f]? = some writeArc) :
    Meets w p f ((writeArcSpec w).withCost fun _ _ => 60) := by
  sep_enter z with hfit
  have h0 : Assn.free dst 15 =
      Assn.list dst [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := rfl
  sep_apply h0
  sep_run
  rfl

end GraphicMI.Ram
