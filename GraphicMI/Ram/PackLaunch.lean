module

public import GraphicMI.Ram.PackNormalize
public import GraphicMI.Ram.PackModel

/-! Reserve the answer cell, descriptor table, unit and original profit
environments, and the restricted input. Only the first environment is
used after the root split. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep Child Normalize ScaledTrial

wram_def launch (init norm : ℕ) (m,s,t,sg,sz,base,N,b,A,k) {
  start := base+1+2*k
  hdr := init(m,N,b,A,start)
  mem[hdr] := N
  mem[hdr+1] := b
  mem[hdr+2] := A
  mem[hdr+3] := sg
  mem[hdr+4] := sz
  n := norm(m,s,t,hdr+5,hdr+5+m)
  return n
}

def launchCode (f : ℕ) :=
  [launch (f+1) (f+3)] ++ (UnitEnv.code (f+1) ++ normCode (f+3))

theorem no_rand (f : ℕ) : ∀ s ∈ launchCode f, s.NoRand := by
  intro s hs
  simp only [launchCode,List.mem_append,List.mem_singleton] at hs
  rcases hs with rfl|hs|hs
  · wram_no_rand
  · exact UnitEnv.no_rand _ _ hs
  · exact norm_no_rand _ _ hs

namespace Addr

variable (x : Addr)
def env (k : ℕ) := x.base+1+2*k
def hdr (m k : ℕ) := x.env k+5+m+m
def mask (m k : ℕ) := x.hdr m k+5
def root (m k : ℕ) := x.mask m k+m
def out (m k : ℕ) := x.root m k+Child.space m
def place (m k : ℕ) : Node.Place := ⟨x.hdr m k,x.sg,x.sz,m,x.root m k,x.out m k⟩
def work (m N b A k : ℕ) :=
  Node.workspace m (x.env k) (x.env k+5) (x.env k+5+m) N b A
end Addr

variable {n m N b k A w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
    (a : Fin m → ℤ) (x : Addr)

theorem space (hs : x.out m k < 2^w) :
    Fresh.Driver.tail w x.base =
      (x.base ↦ 0) * Assn.free (x.base+1) (2*k) * Assn.free (x.env k) (5+m+m) *
      Assn.list (x.hdr m k) [0,0,0,0,0] * Assn.free (x.mask m k) m *
      Assn.free (x.root m k) (Child.space m) * Fresh.Driver.tail w (x.out m k) := by
  have hx : 2^w-x.base = (2*k+((5+m+m)+(5+(m+(Child.space m+(2^w-x.out m k)))))+1) := by
    unfold Addr.out Addr.root Addr.mask Addr.hdr Addr.env at *
    omega
  rw [Fresh.Driver.tail,hx,Assn.free_succ,Assn.free_add' (x.base+1)]
  change _ * (_ * Assn.free (x.env k) _) = _
  rw [Assn.free_add' (x.env k),show x.env k+(5+m+m) = x.hdr m k by unfold Addr.hdr; omega,
    Assn.free_add' (x.hdr m k),Assn.free_add' (x.hdr m k+5),Assn.free_add' (x.hdr m k+5+m)]
  simp only [mul_assoc]
  rfl

noncomputable def initialized (N b A k w : ℕ) :=
  input G a x * (x.base ↦ 0) * Assn.free (x.base+1) (2*k) * x.work m N b A k *
  Assn.list (x.hdr m k) [N,b,A,x.sg,x.sz] * ready G (live G G) Fin.val (x.root m k) *
  Fresh.Driver.tail w (x.out m k)

noncomputable def launchSpec (N b A k w : ℕ) : Spec Unit where
  pre _ args := ⌜args = [m,x.s,x.t,x.sg,x.sz,x.base,N,b,A,k] ∧ x.out m k < 2^w⌝ * before G a x w
  post _ _ v := ⌜v = vertices G (live G G)⌝ * initialized G a x N b A k w

def launchTime (m c : ℕ) := UnitEnv.time m + normTime m c + 130

set_option maxHeartbeats 2400000 in
theorem launch_meets (hw : 7 < 2^w) (hp : p.HasAt f (launchCode f)) :
    Meets w p f ((launchSpec G a x N b A k w).withCost fun _ _ =>
      launchTime m (live G G).card) := by
  have h₀ : p.procs[f]? = some (launch (f+1) (f+3)) := hp.head
  have h : p.HasAt (f+1) (UnitEnv.code (f+1) ++ normCode (f+3)) := tail_at hp
  have hu := UnitEnv.meets (m := m) (N := N) (b := b) (A := A) (x := x.env k)
    (by omega : 5 < 2^w) (head_at h)
  have hn := normalize_meets G hw (p := p) (f := f+3) (tail_at h)
  sep_enter ghost with hs
  have hspace := space x hs
  have hwrap := initialized.eq_def G a x N b A k w
  unfold Addr.work input at hwrap
  unfold Addr.out Addr.root Addr.mask Addr.hdr Addr.env at hs hwrap hspace
  unfold Addr.env at hu
  sep_apply before.eq_def G a x w
  sep_apply input.eq_def G a x
  sep_apply hspace
  sep_step
  subst start
  sep_step from ()
  iterate 5 sep_step
  sep_step from ()
  subst_vars
  sep_apply hwrap.symm
  sep_run
  unfold launchTime
  omega

end GraphicMI.Ram.PackTrial
