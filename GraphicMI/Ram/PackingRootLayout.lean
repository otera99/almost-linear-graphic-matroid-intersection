module

public import GraphicMI.Ram.ScaledHeader
public import GraphicMI.Ram.RawLayout

/-! Corollary 4. Both graphs use the same compact edge indices. Vertex
numbers are local to each graph, and both child packets carry original
edge names. No allocation depends on the largest vertex name. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup TrialDraw Normalize
open Child (graph vertices initialized)
open Raw (Addr)

variable {n r m N b k l A W : ℕ} (G : LGraph (Fin n) (Fin m))
    (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)

def args (m N b A k l env ans dst : ℕ) := x.args m N b A ++ [k,l,env,ans,dst]
def work := x.base+12
def seed (m : ℕ) := work x+Normalize.space m

def ptr (m : ℕ) : Ptr :=
  ⟨x.sg,x.sz,work x+2+m,seed x m,left (work x) m+2*m+1,right (work x) m+2*m+1,0,0⟩

def trial (m c N b A : ℕ) := (ptr x m).pack c c (Sampling.rounds N b A)

def callAddr (m c N b A : ℕ) : ScaledTrial.Addr :=
  let y := left (work x) m
  let z := right (work x) m
  let tmp := seed x m + pairSpace c (Sampling.rounds N b A)
  ⟨y,y+c,y+2*m+1+c,z,z+c,z+2*m+1+c,tmp,tmp+1,tmp+1+Child.bothSpace c⟩

theorem next (m c N b A : ℕ) :
    (callAddr x m c N b A).start = x.base+36*m+41*c+Sampling.rounds N b A+23 := by
  dsimp only [callAddr,seed,work,Normalize.space,pairSpace,Child.bothSpace,Child.space]
  omega

noncomputable def initial (N b A k l W : ℕ) :=
  let S := live G H
  let y := work x
  Raw.input G H a x *
    Assn.list x.base (TrialParams.output N b A k l) *
    (x.base+11 ↦ modulus (scaledAlphabet k l N)) *
    (y ↦ vertices G S) * (y+1 ↦ vertices H S) *
    Assn.list (y+2) (Restrict.bitmap S) *
    Assn.list (y+2+m) (Perturb.indices (Restrict.index S)) *
    initialized (graph G S) (left y m) (left y m+2*m) *
    initialized (graph H S) (right y m) (right y m+2*m) *
    Assn.free (seed x m) (2^W-seed x m)

noncomputable def header (N b A k l : ℕ) :=
  let S := live G H
  let y := work x
  Assn.list x.base (TrialParams.output N b A k l) *
  (x.base+11 ↦ modulus (scaledAlphabet k l N)) *
  (y ↦ vertices G S) * (y+1 ↦ vertices H S) *
  (left y m+2*m ↦ (selected (graph G S) S.card).card) *
  (right y m+2*m ↦ (selected (graph H S) S.card).card)

theorem split_free (x : Addr) (h : work x < 2^W) :
    Assn.free x.base (2^W-x.base) = Assn.free x.base 11 * (x.base+11 ↦ 0) *
      Assn.free (work x) (2^W-work x) := by
  rw [show 2^W-x.base=11+(2^W-work x+1) by unfold work at *; omega,Assn.free_add',
    Assn.free_succ (x.base+11),mul_assoc]
  rfl

theorem split_tail {c : ℕ} (h : (callAddr x m c N b A).start < 2^W) :
    let u := callAddr x m c N b A
    Assn.free (seed x m) (2^W-seed x m) =
      Assn.free (seed x m) (pairSpace c (Sampling.rounds N b A)) *
      (u.tmp ↦ 0) * Assn.free u.out (Child.bothSpace c) * Assn.free u.start (2^W-u.start) := by
  intro u
  rw [show 2^W-seed x m = pairSpace c (Sampling.rounds N b A)+(Child.bothSpace c+(2^W-u.start)+1) by
        unfold u callAddr at *; dsimp only at *; omega,
      Assn.free_add',Assn.free_succ,Assn.free_add']
  simp only [mul_assoc]
  rfl

end GraphicMI.Ram.PackingRoot
