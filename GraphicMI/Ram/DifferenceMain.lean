module

public import GraphicMI.Ram.DifferenceScan
public import GraphicMI.Ram.DifferenceEmit
public import GraphicMI.Ram.Entry

/-!
# Recover all distances from the positive support in one RAM run

The input consists of a zeroed destination, then four arc columns,
then the origin index, shift, arc count and vertex count.
-/

@[expose] public section

namespace GraphicMI.Ram.Difference.Arcs
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (scanP emitP : ℕ) (len) {
  n := mem[len-1]
  m := mem[len-2]
  lim := mem[len-3]
  o := mem[len-4]
  z := scanP(len,len+2*n,n,m,lim,n,n+m,n+m+m,n+m+m+m)
  z := emitP(len,len+2*n,n,lim,o,0)
  return n
}

def prog : Program :=
  ⟨[main 1 2,scan 3 4,emit 5,start 6,merge 5,find,ufInit]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (G : Arcs n m) (L : Labels) (o : Fin n)

def input (U : ℕ) (o : Fin n) := List.replicate n 0 ++ G.fromCells ++ G.toCells ++
  List.ofFn G.cost ++ List.ofFn G.flow ++ [o.val,U,m,n]

@[simp] theorem input_length (U : ℕ) : (G.input U o).length = n+m+m+m+m+4 := by
  simp only [input,List.length_append,List.length_ofFn,from_length,to_length,
    List.length_replicate]
  rfl

theorem split_input (U : ℕ) :
    let xs := G.input U o
    Assn.list 0 (xs ++ List.replicate (2*n+n) 0) =
      Assn.list 0 (List.replicate n 0) * Assn.list n G.fromCells * Assn.list (n+m) G.toCells *
      Assn.list (n+m+m) (List.ofFn G.cost) * Assn.list (n+m+m+m) (List.ofFn G.flow) *
      Assn.list (xs.length-4) [o.val] * Assn.list (xs.length-3) [U] *
      Assn.list (xs.length-2) [m] * Assn.list (xs.length-1) [n] *
      Assn.list xs.length (List.replicate (2*n) 0) *
      Assn.list (xs.length+2*n) (List.replicate n 0) := by
  dsimp only
  rw [input_length, show n+m+m+m+m+4-4 = n+m+m+m+m by omega,
    show n+m+m+m+m+4-3 = n+m+m+m+m+1 by omega,
    show n+m+m+m+m+4-2 = n+m+m+m+m+1+1 by omega,
    show n+m+m+m+m+4-1 = n+m+m+m+m+1+1+1 by omega]
  simp only [input,List.replicate_add,Assn.list_append,zero_add,List.length_append,
    List.length_ofFn,List.length_replicate,from_length,to_length,Assn.list_cons,
    Assn.list_nil,List.length_cons,List.length_nil,mul_one,mul_assoc]

def budget (n m : ℕ) := scanCost n m + emitCost n + 140

set_option maxHeartbeats 1100000 in
theorem main_meets {w : ℕ} (hw : 4 < 2^w) (hU : 4*L.U < 2^w)
    (hs : (G.input L.U o).length + (2*n+n) < 2^w)
    (ht : G.Tight L) (hr : G.Reaches o) (ho : L.D o = 0) :
    Meets w prog 0 (inputSpec (G.input L.U o) (2*n+n) (values L n) (budget n m)) := by
  have hp : prog.procs[0]? = some (main 1 2) := rfl
  have hscan := G.scan_meets L (w := w) (p := prog) (f := 1) (startP := 3) (mergeP := 4)
    (initP := 6) (findP := 5) (by omega) hU ht rfl rfl rfl rfl rfl
  have hlen := G.input_length o L.U
  have hval := values_length (n := n) L
  sep_enter
  sep_apply G.split_input o L.U
  iterate 4 sep_step
  subst n_1 m_1 lim o_1
  sep_step from ()
  sep_apply G.state_eq L m (G.input L.U o).length ((G.input L.U o).length+2*n)
  have hlinked : G.Linked m S := by assumption
  have hemit := emit_meets L o S (w := w) (p := prog) (f := 2) (findP := 5)
    (by omega) hU ho (hr S hlinked) rfl rfl
  sep_step from ()
  sep_run
  unfold budget
  omega

theorem cost_le : budget n m + 2 ≤ 800*(n+m+1)*(Nat.log 2 n+1) := by
  unfold budget scanCost mergeCost emitCost findCost
  nlinarith

theorem runs (ht : G.Tight L) (hr : G.Reaches o) (ho : L.D o = 0) (ω : ℕ → Bool) :
    let xs := G.input L.U o
    ∃ t, RunsTo (wordSize 2 xs) prog xs ω (values L n) t ∧
      t ≤ 800*(n+m+1)*(Nat.log 2 n+1) := by
  let xs := G.input L.U o
  have hlen : xs.length = n+m+m+m+m+4 := input_length ..
  have hmem : ∀ l : List ℕ, L.U ∈ l → L.U ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hx
      rcases List.mem_cons.mp hx with rfl | he
      · exact le_max_left _ _
      · exact (ih he).trans (le_max_right _ _)
  have hmax : L.U ≤ xs.foldr max 0 := hmem xs (by simp [xs,input])
  have hpow := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) xs
  have hw : 4 < 2^wordSize 2 xs := lt_of_le_of_lt (by nlinarith) hpow
  have hU : 4*L.U < 2^wordSize 2 xs := lt_of_le_of_lt (by nlinarith) hpow
  have hs : xs.length + (2*n+n) < 2^wordSize 2 xs := lt_of_le_of_lt (by nlinarith) hpow
  obtain ⟨t,h,k⟩ := runsTo_inputSpec (G.main_meets L o hw hU hs ht hr ho) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) (by simpa using o.pos) ω
  exact ⟨t,h,k.trans cost_le⟩

end GraphicMI.Ram.Difference.Arcs
