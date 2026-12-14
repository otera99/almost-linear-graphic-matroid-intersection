module

public import GraphicMI.Ram.ResultSlices
public import GraphicMI.Ram.ProjectUpdate

/-! Run two updates sequentially over the very same array returned
by the solver. The flag is zero on pairs and one on splits. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots IndexOrder

wram_def both (step : ℕ)
    (m,n,r,o,g,h,q,H,K,j,J,a,A,i,b,flag,dst,m1,m2,x,y,z1,z2) {
  off := flag*m
  right := off+((o+g)+((m+m)+(g+g)))
  act := right+((h+q)+((m+m)+(q+q)))+flag
  u := step(m,n,o,g,H,K,j,J,i,dst+off,dst+act,m1,x,z1)
  u := step(m,r,h,q,H,K,a,A,b,dst+right,dst+(act+off),m2,y,z2)
  return 0
}

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
  (xs : List ℕ) (k l i b flag : ℕ) (S P : Finset (Fin m))

def bothSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (dst : ℕ) (m1 : ℕ) (m2 : ℕ) (x : ℕ) (y : ℕ) (z1 : ℕ) (z2 : ℕ),
    ⌜args = [m,n,r,L.o,L.g,R.o,R.g,levels N,classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,
        Nat.clog 2 l,2^Nat.clog 2 l,i,b,flag,dst,m1,m2,x,y,z1,z2] ∧
      dst+xs.length < 2^w ∧ x+Wire.space m (cells n N) < 2^w ∧
      y+Wire.space m (cells r N) < 2^w ∧
      z1+space m L.o L.g < 2^w ∧ z2+space m R.o R.g < 2^w ∧
      levels N * L.o < 2^w ∧ levels N * R.o < 2^w⌝ *
    Assn.list dst xs * Wire.produced L x * Wire.produced R y *
    Assn.list m1 (CentroidRoots.bits T).toList * Assn.list m2 (CentroidRoots.bits U).toList *
    Assn.free z1 (space m L.o L.g) * Assn.free z2 (space m R.o R.g)
  post _ args q := ⨆ (dst : ℕ) (m1 : ℕ) (m2 : ℕ) (x : ℕ) (y : ℕ) (z1 : ℕ) (z2 : ℕ),
    ⌜args = [m,n,r,L.o,L.g,R.o,R.g,levels N,classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,
        Nat.clog 2 l,2^Nat.clog 2 l,i,b,flag,dst,m1,m2,x,y,z1,z2] ∧ q=0⌝ *
    Assn.list dst xs * Assn.list m1 (CentroidRoots.bits S).toList *
    Assn.list m2 (CentroidRoots.bits P).toList

/-- Keep the unused part as a single named separation-logic atom. -/
def saved (a : Assn) : Assn := a

theorem unsave (a : Assn) : saved a = a := rfl

set_option maxHeartbeats 1600000 in
theorem both_meets {p : Program} {w f step : ℕ} {A B : Finset (Fin m)}
    {left : L.scene.Arc → ℕ} {right : R.scene.Arc → ℕ}
    (hp : p.procs[f]? = some (both step))
    (ha : Meets w p step ((spec L A left k i S w).withCost fun _ _ => time m L.o L.g k))
    (hb : Meets w p step ((spec R B right l b P w).withCost fun _ _ => time m R.o R.g l))
    (h : supplied L R xs left right A B flag) :
    Meets w p f ((bothSpec L R xs k l i b flag S P w).withCost fun _ _ =>
      time m L.o L.g k + time m R.o R.g l + 180) := by
  have h1 := h.1.1
  have h2 := h.1.2.1
  have h3 := h.2.1
  have h4 := h.2.2.1
  unfold sideLen at h1 h2 h3 h4
  have save : True → Meets w p step
      ((spec R B right l b P w).withCost fun _ _ => time m R.o R.g l) := fun _ => hb
  clear hb
  sep_enter v with hd hx hy hs ht hl hr
  obtain ⟨frame₁,hf₁⟩ := h.1.2.2 dst
  obtain ⟨frame₂,hf₂⟩ := h.2.2.2 dst
  unfold sideLen at hf₁ hf₂
  rw [← unsave frame₁] at hf₁
  rw [← unsave frame₂] at hf₂
  iterate 3 sep_step
  subst_vars
  sep_apply hf₁
  sep_step from ()
  sep_apply hf₁.symm
  clear ha
  have hb' := save trivial
  sep_apply hf₂
  sep_step from ()
  sep_apply hf₂.symm
  sep_run

end GraphicMI.Ram.Project
