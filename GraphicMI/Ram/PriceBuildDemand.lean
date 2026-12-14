module

public import GraphicMI.Ram.PriceOrdinary

/-! Demand vector of Lemma 31. All original vertices take one unit
and the new final vertex supplies the entire flow. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

def units (n : ℕ) := Field.rows ((List.replicate n (-1 : ℤ)).map Field.signed)

def supply (n : ℕ) := List.replicate n (-1 : ℤ) ++ [(n : ℤ)]

def bills (n : ℕ) := Field.rows ((supply n).map Field.signed)

@[simp] theorem units_length (n : ℕ) : (units n).length = n*3 := by simp [units]

theorem units_succ (n : ℕ) : units (n+1) = units n ++ [1,1,1] := by
  rw [units,units,List.replicate_add,List.map_append,Field.rows,List.flatMap_append]
  rfl

theorem bills_eq (n : ℕ) : bills n = units n ++ [1,0,n] := by
  have he : (Field.signed n).record = [1,0,n] := by
    simp [Field.record,Field.code,Field.val,signWord,show ¬(n : ℤ) < 0 by omega]
  rw [bills,supply,List.map_append,Field.rows,List.flatMap_append]
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,he,List.append_nil]
  rfl

theorem close_unit (a i : ℕ) :
    Assn.list a (units i) * (a+i*3 ↦ 1) * (a+i*3+1 ↦ 1) * (a+i*3+2 ↦ 1) =
      Assn.list a (units (i+1)) := by
  rw [units_succ,Assn.list_append,units_length]
  simp only [Assn.list_cons,Assn.list_nil,mul_one,mul_assoc]

wram_def writeBills (dst,n) {
  for i in 0 .. n {
    mem[dst] := 1
    mem[dst+1] := 1
    mem[dst+2] := 1
    dst := dst+3
  }
  mem[dst] := 1
  mem[dst+2] := n
  return dst+3
}

def billSpec (w : ℕ) : Spec ℕ where
  pre n args := ⨆ (a : ℕ), ⌜args = [a,n] ∧ 3 < 2^w ∧ a+(n+1)*3 < 2^w⌝ *
    Assn.free a ((n+1)*3)
  post n args r := ⨆ (a : ℕ), ⌜args = [a,n] ∧ r = a+(n+1)*3⌝ * Assn.list a (bills n)

theorem writeBills_meets {w f : ℕ} {p : Program} (hp : p.procs[f]? = some writeBills) :
    Meets w p f ((billSpec w).withCost fun n _ => 55*n+45) := by
  sep_enter n with hw hfit
  have hsplit : Assn.free a ((n+1)*3) =
      Assn.free a (n*3) * Assn.list (a+n*3) [0,0,0] := by
    rw [Nat.succ_mul,Assn.free_add']
    rfl
  sep_apply hsplit
  sep_for fun i => ⟨[a+i*3,n,i], i ≤ n, 35*(n-i)+25,
    [Assn.list a (units i),Assn.free (a+i*3) ((n-i)*3),Assn.list (a+n*3) [0,0,0]]⟩
  · sep_apply demand_open a hhi
    simp only [Assn.list_cons,Assn.list_nil,mul_one]
    iterate 3 sep_step
    sep_apply close_unit a i
    sep_run
  · iterate 2 sep_step
    have hj : Assn.list a (units n) * Assn.list (a+n*3) [1,0,n] = Assn.list a (bills n) := by
      rw [bills_eq,Assn.list_append,units_length]
    sep_apply hj
    sep_run
  · simp [show units 0 = [] by rfl]
    exact Assn.credits_le_gc (by omega)

end GraphicMI.Ram.PriceBuild
