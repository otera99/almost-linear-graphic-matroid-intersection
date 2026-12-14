module

public import GraphicMI.Ram.EulerHalf

/-!
# Computing a selected unit circulation on the word RAM

Read the binary selector from low to high, exactly in the order of
`Euler.Indexed.bits`. The input array is updated in place. The same
scratch words are used in each pass, including the first.
-/

@[expose] public section
namespace GraphicMI.Ram.Euler
open WordRAM WordRAM.Sep WordRAM.Std MaxFlow.Euler.Indexed

variable {V A : Type*} {n m r w : ℕ} (ev : V ≃ Fin n) (ea : A ≃ Fin m)
  (tail head : A → V) (g : A → ℕ) (i : Fin (2^r))

def low (k : ℕ) : Fin 2 := ⟨k%2,by omega⟩

theorem bits_low (i : Fin (2^(r+1))) : (bits r i).1 = low i.val := rfl
theorem bits_high (i : Fin (2^(r+1))) : (bits r i).2.val = i.val/2 := rfl

def pass (z : (A → ℕ) × ℕ) :=
  (halve ev ea tail head z.1 (low z.2),z.2/2)

def iter (j : ℕ) := (pass ev ea tail head)^[j] (g,i.val)

theorem iter_next (j : ℕ) :
    iter ev ea tail head g i (j+1) = pass ev ea tail head (iter ev ea tail head g i j) :=
  Function.iterate_succ_apply' _ _ _

theorem iter_lt (hg : ∀ a, g a < 2^w) (j : ℕ) (a : A) :
    (iter ev ea tail head g i j).1 a < 2^w := by
  induction j with
  | zero => exact hg a
  | succ j ih =>
    rw [iter_next]
    exact (halve_le _ _ _ _ _ _ a).trans_lt ih

theorem iter_eq :
    (iter ev ea tail head g i r).1 = get ea (sample ev ea tail head r g i) := by
  induction r generalizing g with
  | zero =>
    change g = get ea (Vector.ofFn fun j => g (ea.symm j))
    exact (get_tabulate ea g).symm
  | succ r ih =>
    rw [iter,Function.iterate_succ_apply,sample]
    exact ih (halve ev ea tail head g (bits r i).1) (bits r i).2

wram_def sampleFlow (divide : ℕ) (n,m,src,dst,flow,hs,ln,mk,r,i) {
  for j in 0 .. r {
    z := divide(n,m,src,dst,flow,hs,ln,mk,i%2)
    i := i/2
  }
  return 0
}

def sampleSpec : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (hs : ℕ) (ln : ℕ) (mk : ℕ),
    ⌜args = [n,m,src,dst,flow,hs,ln,mk,r,i.val]⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list flow (table ea g) * workspace n m hs ln mk
  post _ args u := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (hs : ℕ) (ln : ℕ) (mk : ℕ),
    ⌜args = [n,m,src,dst,flow,hs,ln,mk,r,i.val] ∧ u=0⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list flow (table ea (get ea (sample ev ea tail head r g i))) *
      workspace n m hs ln mk

def sampleTime (n m r : ℕ) := r*(halfTime n m+40)+20

variable [DecidableEq V] [DecidableEq A]

set_option maxHeartbeats 1400000 in
theorem sample_meets {p : Program} {f cut build walk divide clear : ℕ}
    (hp : p.procs[f]? = some (sampleFlow cut))
    (hcut : p.procs[cut]? = some (split build walk divide clear))
    (hbuild : p.procs[build]? = some prepare)
    (hwalk : p.procs[walk]? = some traverse)
    (hdivide : p.procs[divide]? = some round)
    (hclear : p.procs[clear]? = some fill)
    (hw : 2 < 2^w) (hm : n+2*m < 2^w) (hg : ∀ a, g a < 2^w) :
    Meets w p f ((sampleSpec ev ea tail head g i).withCost fun _ _ => sampleTime n m r) := by
  sep_enter
  sep_for (fun j (u : ℕ) =>
    ⟨[n,m,src,dst,flow,hs,ln,mk,r,(iter ev ea tail head g i j).2,j,u],
      j ≤ r,(r-j)*((halfTime n m:ℤ)+30)+4,
      [Assn.list src (endpoints ev ea tail),Assn.list dst (endpoints ev ea head),
        Assn.list flow (table ea (iter ev ea tail head g i j).1),workspace n m hs ln mk]⟩) with z₀
  · let t := iter ev ea tail head g i j
    have ht := split_meets ev ea tail head t.1 (low t.2) hcut hbuild hwalk hdivide hclear
      hw hm (iter_lt ev ea tail head g i hg j)
    have hl : (low t.2).val = (iter ev ea tail head g i j).2%2 := rfl
    have hn := iter_next ev ea tail head g i j
    sep_step from ()
    sep_run
    all_goals simp only [hn,pass,t]
  · have hfin := iter_eq ev ea tail head g i
    sep_run
  simp only [sampleTime,Nat.sub_zero]; push_cast; nlinarith

end GraphicMI.Ram.Euler
