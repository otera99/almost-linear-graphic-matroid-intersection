module

public import GraphicMI.Ram.ScaledHeader

/-! Space for a scaled split starts at the children. It is followed by
the dimension table, the two random arrays, the writable masks, the two
signed cost buffers, the result pointer and the solver workspace. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM WordRAM.Sep TrialSetup CentroidRoots Fresh.Driver

set_option maxHeartbeats 1800000
structure Place where
  env : ℕ
  sg : ℕ
  sz : ℕ
  mp : ℕ
  x : ℕ
  out : ℕ

variable (z : Place)

def Place.slot := z.x+3*z.mp
def Place.hdr (m : ℕ) := z.out+(36*m+6)
def Place.base (m : ℕ) := z.hdr m+11
def Place.finish (m N b A : ℕ) := z.base m+splitSpace m (Sampling.rounds N b A)
def Place.scratch (m N b A : ℕ) :=
  Addr.mk (z.x+m) (z.x+m+m) (z.slot+1+1+m) 0 0 0 (z.finish m N b A) z.out (z.finish m N b A+1)
def Place.ptr (m : ℕ) :=
  Ptr.mk z.sg z.sz z.x (z.base m) (z.slot+1+1) 0 0 0
def Place.trial (m N b A : ℕ) :=
  (z.ptr m).pack m (m+m) (Sampling.rounds N b A)

variable {m M n N w b A k : ℕ} {G : LGraph (Fin n) (Fin m)}
    (X : Source G N) (a : Fin M → ℤ) (id : Fin m → Fin M)

def config (N b A : ℕ) :=
  Assn.list z.env [N,b,A,z.sg,z.sz]

def environment (env sg sz N b A : ℕ) (a : Fin M → ℤ) :=
  Assn.list env [N,b,A,sg,sz] *
    (Assn.list sg (Perturb.signs a) * Assn.list sz (Perturb.mags a))

def params (k n : ℕ) := [z.env,k,z.mp,z.x,n,z.out]

noncomputable def save (b A : ℕ) :=
  environment z.env z.sg z.sz N b A a *
    Fresh.Driver.input X (fun i => (id i).val) z.mp z.x *
    Assn.free z.out (Child.bothSpace m) * tail w (z.base m)

noncomputable def frame (b A k : ℕ) :=
  config z N b A * (z.slot ↦ m) * (z.slot+1 ↦ (selected G m).card) *
    Assn.list (z.hdr m) (TrialParams.output N b A (k/2) (k-k/2))

noncomputable def pre (b A w : ℕ) :=
  Split.pre X (z.trial m N b A) (z.scratch m N b A) a id b A w

theorem reserve (hs : z.base m < 2^w) :
    tail w z.out = Assn.free z.out (Child.bothSpace m) *
      Assn.free (z.hdr m) 11 * tail w (z.base m) := by
  have hh : z.out+Child.bothSpace m = z.hdr m := by rw [Child.bothSpace_eq]; rfl
  rw [tail,show 2^w-z.out = Child.bothSpace m+(11+(2^w-z.base m)) by
    unfold Place.base at *; omega,Assn.free_add',hh,Assn.free_add',mul_assoc]
  rfl

theorem prepare (hs : z.base m < 2^w) :
    environment z.env z.sg z.sz N b A a *
        Fresh.Driver.input X (fun i => (id i).val) z.mp z.x * tail w z.out =
      Assn.free (z.hdr m) 11 * save (w := w) z X a id b A := by
  rw [reserve z hs]
  unfold save
  ac_rfl

theorem isolate (hs : z.finish m N b A+1 < 2^w) :
    Assn.list (z.hdr m) (TrialParams.output N b A (k/2) (k-k/2)) *
      save (w := w) z X a id b A = pre z X a id b A w * frame z (G := G) (N := N) b A k := by
  have h : tail w (z.base m) =
      Assn.free (z.base m) (splitSpace m (Sampling.rounds N b A)) *
        ((z.finish m N b A ↦ 0) * tail w (z.finish m N b A+1)) := by
    rw [tail,show 2^w-z.base m =
        splitSpace m (Sampling.rounds N b A)+((2^w-(z.finish m N b A+1))+1) by
      unfold Place.finish at *; omega,Assn.free_add',Assn.free_succ]
    rfl
  dsimp only [pre,Split.pre,Place.trial]
  rw [split_alloc]
  unfold save
  rw [h]
  dsimp only [environment,Fresh.Driver.input,frame,config,Place.slot,Place.ptr,Split.fixed,
    Split.columns,Place.scratch,TrialSetup.input,initial,tail]
  have h₁ : Child.data (fun i => (id i).val) = Perturb.indices id := rfl
  have h₂ : srcCells G = EntryScan.names G.src := rfl
  have h₃ : dstCells G = EntryScan.names G.dst := rfl
  rw [h₁,h₂,h₃]
  ac_rfl

theorem flat_pre : Flat (pre z X a id b A w) := by
  unfold pre Split.pre splitInput TrialSetup.input Split.fixed Split.columns
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list

theorem restore {hf : Heap} {st : State} {y : ℕ} {I B : Finset (Fin m)}
    (h : Owned w hf (Split.output (G := G) (z.trial m N b A) (z.scratch m N b A) a id I B w y *
      frame (G := G) (N := N) z b A k) st) :
    Owned w hf (environment z.env z.sg z.sz N b A a *
      Child.both G G I B (fun i => (id i).val) z.out * tail w y) st := by
  let other := (z.slot ↦ m) * (z.slot+1 ↦ (selected G m).card) *
    Assn.list (z.hdr m) (TrialParams.output N b A (k/2) (k-k/2))
  apply Owned.discard (R := other)
  · apply h.mono
    apply le_of_eq
    dsimp only [other,frame,config,environment,Split.output,Split.profits,Place.trial,Place.ptr,
      Ptr.pack,Place.scratch,tail]
    ac_rfl
  · unfold environment Child.both Child.ready Child.initialized Child.rootsAt tail
    repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
      (apply Flat.sup; intro)

end GraphicMI.Ram.ScaledTrial.Node
