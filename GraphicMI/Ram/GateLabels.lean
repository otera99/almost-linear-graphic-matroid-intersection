module

public import GraphicMI.Ram.CentroidWiring
public import GraphicMI.Ram.ExchangeChase

/-! The sparse exit records also determine the forest labels used when
updating the mask. Pack nonzero records, undoing the sentinel offset. -/

@[expose] public section
namespace GraphicMI.Ram.CentroidRoots
open WordRAM WordRAM.Sep WordRAM.Std Prefix

namespace GateScan

wram_def labels (n,edge,dst) {
  k := 0
  for i in 0 .. n {
    e := mem[edge+i]
    if e {
      mem[dst+k] := e-1
      k := k+1
    }
  }
  return k
}

variable {n : ℕ} (a : Fin n → ℕ)

def unbias (x : Fin n) := a x - 1

def labelSpec : Spec (List ℕ) where
  pre xs args := ⨆ (edge : ℕ) (dst : ℕ),
    ⌜args = [n,edge,dst] ∧ xs.length = count a n⌝ *
    Assn.list edge (List.ofFn a) * Assn.list dst xs
  post _ args k := ⨆ (edge : ℕ) (dst : ℕ),
    ⌜args = [n,edge,dst] ∧ k = count a n⌝ *
    Assn.list edge (List.ofFn a) * Assn.list dst ((kept a n).map (unbias a))

theorem labels_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : n < 2^w)
    (hp : p.procs[f]? = some labels) :
    Meets w p f ((labelSpec a).withCost fun _ _ => 50*n+20) := by
  have hlen : (List.ofFn a).length = n := List.length_ofFn
  sep_enter xs
  sep_step
  sep_for (fun i (e : ℕ) => ⟨[n,edge,dst,count a i,i,e],i ≤ n,36*(n-i)+6,
    [Assn.list edge (List.ofFn a), Assn.list dst (buf a (unbias a) xs i)]⟩) with e
  · have hc := count_le a i
    iterate 2 sep_step
    · have hrw : e_1 = a ⟨i,hhi⟩ := by simpa using he_1
      have hh : a ⟨i,hhi⟩ ≠ 0 := by rwa [← hrw]
      have hl := buf_length a (unbias a) xs h i hhi hh
      have hj := count_hit a i hhi hh
      sep_run
      simpa [unbias,hrw] using buf_write a (unbias a) xs h i hhi hh
    · have hrw : e_1 = a ⟨i,hhi⟩ := by simpa using he_1
      have hh : a ⟨i,hhi⟩ = 0 := by rwa [← hrw]
      have hj := count_skip a i hhi hh
      sep_run
      simp [buf,kept_succ a i hhi,hh,hj]
  · sep_run
    exact buf_full _ _ _ h

end GateScan

open Sparse

theorem Side.gateLabels {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (L : Side G T N) :
    (kept (edge L.matrix) (cells n N)).map (GateScan.unbias (edge L.matrix)) =
      Exchange.labels (Equiv.refl _) L.matchesRows.gates L.shape.realization := by
  rw [L.positions,Exchange.labels,Euler.table]
  apply congrArg List.ofFn
  funext i
  rw [GateScan.unbias,edge,Equiv.symm_apply_apply,L.matchesRows.exit]
  rfl

end GraphicMI.Ram.CentroidRoots
