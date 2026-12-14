module

public import GraphicMI.Ram.CentroidSchedule
public import GraphicMI.Ram.CentroidWiring
public import GraphicMI.Ram.CentroidRegionCost

/-! Allocate one slot per compact vertex, shared by all the regions.
The three output fields are read at self-representatives only. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Schedule

open LGraph TreeCuts Median EntryScan WordRAM WordRAM.Sep WordRAM.Std

wram_def group (n,key,deg,sz,vol,seed) {
  for i in 0 .. n {
    j := n-1-i
    p := mem[key+j]
    mem[seed+p] := j
    mem[sz+p] := mem[sz+p]+1
    mem[vol+p] := mem[deg+j]+mem[vol+p]
  }
  return 0
}

variable {n : ℕ} (key : Fin n → Fin n) (adj : Fin n → List (Fin n))

def spec : Spec Unit where
  pre _ args :=
    ⨆ (g : ℕ) (deg : ℕ) (sz : ℕ) (vol : ℕ) (seed : ℕ),
    ⌜args = [n,g,deg,sz,vol,seed]⌝ *
    Assn.list g (names key) * Assn.list deg (List.ofFn (degree adj)) *
    Assn.list sz (List.replicate n 0) * Assn.list vol (List.replicate n 0) *
    Assn.list seed (List.replicate n 0)
  post _ args ret :=
    ⨆ (g : ℕ) (deg : ℕ) (sz : ℕ) (vol : ℕ) (seed : ℕ),
    ⌜args = [n,g,deg,sz,vol,seed] ∧ ret = 0⌝ *
    Assn.list g (names key) * Assn.list deg (List.ofFn (degree adj)) *
    Assn.list sz (List.ofFn (size key n)) * Assn.list vol (List.ofFn (volume key adj n)) *
    Assn.list seed (List.ofFn (start key n))

set_option maxHeartbeats 1400000 in
theorem group_meets {P : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : n < 2^w)
    (hb : Search.budget adj Finset.univ < 2^w)
    (hp : P.procs[f]? = some group) :
    Meets w P f ((spec key adj).withCost fun _ _ => 98*n+20) := by
  have hk := names_length key
  have hd : (List.ofFn (degree adj)).length = n := List.length_ofFn
  sep_enter
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[n,g,deg,sz,vol,seed,i,q.1,q.2],i ≤ n,85*(n-i)+6,
      [Assn.list g (names key),Assn.list deg (List.ofFn (degree adj)),
       Assn.list sz (List.ofFn (size key i)),Assn.list vol (List.ofFn (volume key adj i)),
       Assn.list seed (List.ofFn (start key i))]⟩) with ⟨u,v⟩
  · let x : Fin n := ⟨n-1-i,by omega⟩
    have hx : (names key)[n-1-i] = (key x).val := by simp [names,x]
    have hl := (key x).isLt
    have hs : (List.ofFn (size key i)).length = n := List.length_ofFn
    have hv : (List.ofFn (volume key adj i)).length = n := List.length_ofFn
    have ht : (List.ofFn (start key i)).length = n := List.length_ofFn
    obtain ⟨h₁,h₂,h₃⟩ := step key adj i hhi
    obtain ⟨ha,hc⟩ := bound key adj (i+1) (key x)
    rw [h₁,Function.update_self] at ha
    rw [h₂,Function.update_self] at hc
    have hsz : (List.ofFn (size key i))[(key x).val] = size key i (key x) := by simp
    have hvl : (List.ofFn (volume key adj i))[(key x).val] = volume key adj i (key x) := by simp
    have hdeg : (List.ofFn (degree adj))[n-1-i] = degree adj x := by simp [x]
    sep_step
    subst j
    sep_step
    rw [hx] at hp_1
    subst p
    sep_run
    all_goals simp only [List.getElem_ofFn,Fin.eta,h₁,h₂,h₃,set_word,x]
    all_goals omega
  · sep_run

end GraphicMI.Ram.CentroidRoots.Schedule
