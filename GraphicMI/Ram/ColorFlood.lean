module

public import GraphicMI.Ram.ColorWalk

/-! Relocatable linear-time traversal of a directed graph. -/

@[expose] public section
namespace GraphicMI.Ram.Flood
open WordRAM WordRAM.Sep

wram_def run (prep visit : ℕ) (n,m,a,b,r,work,out) {
  s := prep(m,a,work,work+n)
  s := visit(n,m,b,r,work,work+n,work+n+m,out)
  return 0
}

def code (f : ℕ) := [run (f+1) (f+2),prepare,traverse]

variable {n m w f : ℕ} (src dst : Fin m → Fin n) (r : Fin n)

def spec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (b : ℕ) (work : ℕ) (out : ℕ),
    ⌜args = [n,m,a,b,r.val,work,out] ∧ work+n+m+n < 2^w⌝ *
      Assn.list a (column src) * Assn.list b (column dst) *
      Assn.free work (n+m+n) * Assn.free out n
  post _ args z := ⨆ (a : ℕ) (b : ℕ) (work : ℕ) (out : ℕ),
    ⌜args = [n,m,a,b,r.val,work,out] ∧ z=0⌝ *
      Assn.list a (column src) * Assn.list b (column dst) *
      Assn.list out (List.ofFn (height src dst r))

theorem run_meets {p : Program} (hp : p.HasAt f (code f))
    (hm : n+m+2 < 2^w) :
    Meets w p f ((spec src dst r w).withCost fun _ _ => 200*(n+m)+140) := by
  have h0 : p.procs[f]? = some (run (f+1) (f+2)) := hp.head
  have h1 := prepare_meets src (p := p) (f := f+1) (w := w)
    (hp 1 (by simp [code])) (by omega)
  have h2 := traverse_meets src dst r (prog := p) (f := f+2) (w := w)
    (hp 2 (by simp [code])) hm
  sep_enter ghost with hw
  have hs : Assn.free work (n+m+n) =
      Assn.free work n * Assn.free (work+n) m * Assn.free (work+n+m) n := by
    rw [Assn.free_add',Assn.free_add',← Nat.add_assoc]
  sep_apply hs
  sep_step from ()
  sep_step from ()
  sep_run

end GraphicMI.Ram.Flood
