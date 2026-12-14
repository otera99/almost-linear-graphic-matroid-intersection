module

public import GraphicMI.Ram.NormalizePrepare
public import GraphicMI.Ram.NormalizePublish
public import GraphicMI.Ram.PriceSample

/-! One ordinary trial on the original input columns. The public output
consists of one acceptance bit and a payload of three columns. Parameter
generation, compaction and all solver allocations follow this buffer. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup TrialDraw Normalize
open Child (graph vertices initialized)

structure Addr where
  s : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  sg : ℕ
  sz : ℕ
  base : ℕ

namespace Addr

variable (x : Addr)

def args (m N b A : ℕ) := [m,x.s,x.t,x.u,x.v,x.sg,x.sz,x.base,N,b,A]
def hdr (m : ℕ) := x.base+1+3*m
def work (m : ℕ) := x.hdr m+11
def seed (m : ℕ) := x.work m+Normalize.space m+2*m

def trial (m c N b A : ℕ) :=
  (trialPtr m x.sg x.sz (x.work m)).pack c c (ordinaryCount N b A)

def call (m c N b A : ℕ) : PriceLink.TrialAddr :=
  let y := left (x.work m) m
  let z := right (x.work m) m
  let tmp := x.seed m + pairSpace c (ordinaryCount N b A)
  ⟨y,y+c,y+2*m+1+c,z,z+c,z+2*m+1+c,addresses (x.work m) m c,tmp,tmp+1,tmp+1+3*c⟩

theorem next (m c N b A : ℕ) :
    (x.call m c N b A).start = x.base+41*m+8*c+ordinaryCount N b A+17 := by
  unfold call seed work hdr Normalize.space pairSpace
  dsimp only
  omega

end Addr

variable {n r m N b A W : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
  (a : Fin m → ℤ) (x : Addr)

def original :=
  Assn.list x.s (srcCells G) * Assn.list x.t (dstCells G) *
  Assn.list x.u (srcCells H) * Assn.list x.v (dstCells H)

def input :=
  original G H x * Assn.list x.sg (Perturb.signs (-a)) * Assn.list x.sz (Perturb.mags (-a))

def before (W : ℕ) := input G H a x * Assn.free x.base (2^W-x.base)

def after (W B last : ℕ) (result : Option (Certified (Fin m))) :=
  input G H a x * (x.base ↦ PriceLink.status result) *
  Assn.list (x.base+1) (PriceLink.buffer B result) * Assn.free last (2^W-last)

noncomputable def initial (N b A W : ℕ) :=
  let S := live G H
  let base := x.work m
  original G H x * (x.base ↦ 0) * Assn.free (x.base+1) (3*m) *
    Assn.list (x.hdr m) (TrialParams.output N b A 1 1) *
    (base ↦ vertices G S) * (base+1 ↦ vertices H S) *
    Assn.list (base+2) (Restrict.bitmap S) *
    TrialSetup.input (-a) (Restrict.index S) (trialPtr m x.sg x.sz base) *
    initialized (graph G S) (left base m) (left base m+2*m) *
    initialized (graph H S) (right base m) (right base m+2*m) *
    (negCosts (a ∘ Restrict.index S) (addresses base m S.card)).mem *
    Assn.free (x.seed m) (2^W-x.seed m)

theorem split_free (x : Addr) (h : x.work m < 2^W) :
    Assn.free x.base (2^W-x.base) = (x.base ↦ 0) * Assn.free (x.base+1) (3*m) *
    Assn.free (x.hdr m) 11 * Assn.free (x.work m) (2^W-x.work m) := by
  rw [show 2^W-x.base = (3*m + (11+(2^W-x.work m)))+1 by
    unfold Addr.work Addr.hdr at *; omega,Assn.free_succ,Assn.free_add',Assn.free_add' (x.base+1+3*m)]
  simp only [mul_assoc]
  rfl

theorem split_tail (x : Addr) {c : ℕ} (h : (x.call m c N b A).start < 2^W) :
    let u := x.call m c N b A
    Assn.free (x.seed m) (2^W-x.seed m) =
      Assn.free (x.seed m) (pairSpace c (ordinaryCount N b A)) *
      (u.tmp ↦ 0) * Assn.free u.out (3*c) * Assn.free u.start (2^W-u.start) := by
  intro u
  rw [show 2^W-x.seed m = pairSpace c (ordinaryCount N b A)+(3*c+(2^W-u.start)+1) by
        unfold u Addr.call at *; dsimp only at *; omega,
      Assn.free_add',Assn.free_succ,Assn.free_add']
  simp only [mul_assoc]
  rfl

end GraphicMI.Ram.Raw
