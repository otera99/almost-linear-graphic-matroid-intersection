module

public import GraphicMI.Ram.PeelData

/-! Linear initialization by accumulating two contributions per label.
The counter table may have polynomially many slots. Its untouched
entries are zero by the initial memory convention. -/

@[expose] public section
namespace GraphicMI.Ram.Peel
open WordRAM WordRAM.Sep WordRAM.Std

wram_def build (m,a,t) {
  for i in 0 .. m {
    x := mem[a+i]
    y := mem[a+m+i]
    z := mem[t+x]
    v := mem[t+y]
    mem[t+x] := z + (m+1+i)
    mem[t+y] := v + (m+1+i)
  }
  return 0
}

variable {m n w f : ℕ} {p : Program} (G : LGraph ℕ (Fin m))

def buildSpec (n : ℕ) : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (t : ℕ), ⌜args = [m,a,t]⌝ *
    Assn.list a (ends G) * Assn.free t n
  post _ args r := ⨆ (a : ℕ) (t : ℕ), ⌜args = [m,a,t] ∧ r = 0⌝ *
    Assn.list a (ends G) * Assn.list t (counters G Finset.univ n)

theorem src (e : Fin m) : (ends G)[e.val]'(by rw [ends_length]; omega) = G.src e := by
  simp only [ends,List.getElem_append_left (show e.val < (List.ofFn G.src).length by simp)]
  simp

theorem dst (e : Fin m) : (ends G)[m+e.val]'(by rw [ends_length]; omega) = G.dst e := by
  simp [ends,List.getElem_append_right]

set_option maxHeartbeats 1800000 in
theorem build_meets (hg : G.Loopless) (hfit : Fits G n)
    (hp : p.procs[f]? = some build) (hw : m*(2*(m+1))+2*(m+1) < 2^w) :
    Meets w p f ((buildSpec G n).withCost fun _ _ => 70*m+20) := by
  have hl := ends_length G
  have hw' : 2*(m+1) < 2^w := by omega
  sep_enter ghost
  have hz : Assn.free t n = Assn.list t (counters G (before m 0) n) := by
    rw [before_zero,load_empty]; rfl
  sep_apply hz
  sep_for (fun i (q : ℕ × ℕ × ℕ × ℕ) => ⟨[m,a,t,i,q.1,q.2.1,q.2.2.1,q.2.2.2], i ≤ m, 60*(m-i)+5,
    [Assn.list a (ends G),Assn.list t (counters G (before m i) n)]⟩) with ⟨x₀,y₀,z₀,v₀⟩
  · let e : Fin m := ⟨i,hhi⟩
    have hs : (ends G)[i]'(by omega) = G.src e := src G e
    have hd : (ends G)[m+i]'(by omega) = G.dst e := dst G e
    have hds : (ends G)[i]'(by omega) < n := hs ▸ (hfit e).1
    have hdd : (ends G)[m+i]'(by omega) < n := hd ▸ (hfit e).2
    have hn := load_length G (before m i) n
    have hm (v : ℕ) (hv : v < n) :
        (counters G (before m i) n)[v]'(by omega) + (m+1+i) < 2^w := by
      rw [read]
      have := (bound G (before m i) v).2
      omega
    have hu := hm _ hds
    have hv := hm _ hdd
    sep_run
    subst z v x y
    simp only [read,hs,hd]
    exact load_insert G hg e n
  · sep_run

end GraphicMI.Ram.Peel
