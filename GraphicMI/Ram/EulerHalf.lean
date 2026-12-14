module

public import GraphicMI.Ram.EulerWalk
public import GraphicMI.Ram.EulerRound

/-! One Euler pass, including clearing all scratch cells for reuse. -/

@[expose] public section
namespace GraphicMI.Ram.Euler
open WordRAM WordRAM.Sep WordRAM.Std MaxFlow.Euler.Indexed

variable {V A : Type*} {n m w : ℕ} (ev : V ≃ Fin n) (ea : A ≃ Fin m)
  (tail head : A → V) (g : A → ℕ) (b : Fin 2)

wram_def split (build walk divide clear : ℕ) (n,m,src,dst,flow,hs,ln,mk,coin) {
  z := build(m,src,dst,flow,hs,ln)
  z := walk(n,m,src,dst,hs,ln,mk)
  z := divide(m,flow,mk,coin)
  z := clear(hs,n,0)
  z := clear(ln,2*m,0)
  z := clear(mk,m,0)
  return 0
}

def workspace (n m hs ln mk : ℕ) :=
  Assn.list hs (List.replicate n 0) * Assn.list ln (List.replicate (2*m) 0) *
    Assn.list mk (List.replicate m 0)

def splitSpec : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (hs : ℕ) (ln : ℕ) (mk : ℕ),
    ⌜args = [n,m,src,dst,flow,hs,ln,mk,b.val]⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list flow (table ea g) * workspace n m hs ln mk
  post _ args r := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (hs : ℕ) (ln : ℕ) (mk : ℕ),
    ⌜args = [n,m,src,dst,flow,hs,ln,mk,b.val] ∧ r=0⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list flow (table ea (halve ev ea tail head g b)) * workspace n m hs ln mk

def halfTime (n m : ℕ) := 160*n+500*m+240

variable [DecidableEq V] [DecidableEq A]

set_option maxHeartbeats 1600000 in
theorem split_meets {p : Program} {f build walk divide clear : ℕ}
    (hp : p.procs[f]? = some (split build walk divide clear))
    (hbuild : p.procs[build]? = some prepare)
    (hwalk : p.procs[walk]? = some traverse)
    (hdivide : p.procs[divide]? = some round)
    (hclear : p.procs[clear]? = some fill)
    (hw : 2 < 2^w) (hm : n+2*m < 2^w) (hg : ∀ a, g a < 2^w) :
    Meets w p f ((splitSpec ev ea tail head g b).withCost fun _ _ => halfTime n m) := by
  have h1 := prepare_meets ev ea tail head g hbuild hw (by omega)
  have h2 := traverse_meets ev ea tail head g hwalk hw hm (List.replicate (2*m) 0)
    List.length_replicate
  have h3 := round_meets ev ea tail head g b hdivide hw hg
  have h4 := fill_meets (w := w) hclear
  have hh := heads_length ev ea (stage ev ea tail head g (n+2*m)).adj
  have hl := next_len ea tail head g (List.replicate (2*m) 0) m
  rw [List.length_replicate] at hl
  have hk := marks_length ea (get ea (flags ev ea tail head g))
  sep_enter
  sep_apply workspace.eq_def n m hs ln mk
  sep_step from (List.replicate (2*m) 0)
  sep_step from ()
  sep_step from ()
  sep_step from (heads ev ea (stage ev ea tail head g (n+2*m)).adj,0)
  sep_step from (next ea tail head g (List.replicate (2*m) 0) m,0)
  sep_step from (marks ea (get ea (flags ev ea tail head g)),0)
  sep_apply (workspace.eq_def n m hs ln mk).symm
  sep_run
  unfold halfTime
  omega

end GraphicMI.Ram.Euler
