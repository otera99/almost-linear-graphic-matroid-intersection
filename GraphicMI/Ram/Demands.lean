module

public import GraphicMI.Ram.ConcreteRecords

/-! Zero demands are signed fields with a nonzero tag. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

def demandRows (n : ℕ) := Field.rows ((List.replicate n (0:ℤ)).map Field.signed)

@[simp] theorem demandRows_length (n : ℕ) : (demandRows n).length = n*3 := by
  simp [demandRows]

theorem demandRows_succ (i : ℕ) : demandRows (i+1) = demandRows i ++ [1,0,0] := by
  rw [demandRows,demandRows,List.replicate_add,List.map_append,Field.rows,
    List.flatMap_append]
  rfl

theorem demand_open (a : ℕ) {n i : ℕ} (h : i < n) :
    Assn.free (a+i*3) ((n-i)*3) = (a+i*3 ↦ 0) *
    Assn.list (a+i*3+1) [0,0] * Assn.free (a+(i+1)*3) ((n-(i+1))*3) := by
  rw [show (n-i)*3 = 3+(n-(i+1))*3 by omega,Assn.free_add',
    show a+i*3+3 = a+(i+1)*3 by omega,Assn.free_succ]
  rfl

theorem demand_close (a i : ℕ) :
    Assn.list a (demandRows i) * (a+i*3 ↦ 1) * Assn.list (a+i*3+1) [0,0] =
    Assn.list a (demandRows (i+1)) := by
  rw [demandRows_succ,Assn.list_append,demandRows_length,mul_assoc]
  simp only [Assn.list_cons]

wram_def writeDemands (dst,n) {
  for i in 0 .. n {
    mem[dst] := 1
    dst := dst+3
  }
  return dst
}

def demandSpec (w : ℕ) : Spec ℕ where
  pre n args := ⨆ (a : ℕ), ⌜args = [a,n] ∧ 1 < 2^w ∧ a+n*3 < 2^w⌝ * Assn.free a (n*3)
  post n args r := ⨆ (a : ℕ), ⌜args = [a,n] ∧ r = a+n*3⌝ * Assn.list a (demandRows n)

theorem writeDemands_meets {w f : ℕ} {p : Program} (hp : p.procs[f]? = some writeDemands) :
    Meets w p f ((demandSpec w).withCost fun n _ => 35*n+16) := by
  sep_enter n with hw hfit
  sep_for fun i => ⟨[a+i*3,n,i], i ≤ n, 22*(n-i)+5,
    [Assn.list a (demandRows i),Assn.free (a+i*3) ((n-i)*3)]⟩
  · sep_apply demand_open a hhi
    sep_step
    sep_apply demand_close a i
    sep_run
  · sep_run
  · simp [show demandRows 0 = [] by rfl]
    exact Assn.credits_le_gc (by omega)

end GraphicMI.Ram
