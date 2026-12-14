module

public import GraphicMI.Ram.PriceTrialDet
public import GraphicMI.Ram.OwnedFrame
public import GraphicMI.Ram.TrialSetupLayout

/-! Concrete arguments and heap predicates for connecting the ordinary
draws to the deterministic trial body. Negative signs and magnitudes at
the original label positions are used with flip=true. Separate compact
columns hold the original negated costs for the price construction. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots TrialSetup

structure TrialAddr where
  src : ℕ
  dst : ℕ
  roots : ℕ
  src' : ℕ
  dst' : ℕ
  roots' : ℕ
  costs : ℕ × ℕ
  tmp : ℕ
  out : ℕ
  start : ℕ

variable {m n r N b count A W d j : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} (X : Source G N) (Y : Source H N)
    (v : Ptr) (u : TrialAddr) (a : Fin m → ℤ)
    (τ : AlgorithmTape (Fin m) N b A)

noncomputable def arguments (A count : ℕ) :=
  [m,n,r,levels N,(selected G m).card,(selected H m).card,N,u.src,u.dst,v.mask,u.roots,
    u.src',u.dst',v.mask+m,u.roots',(v.first m).1,(v.first m).2,u.start,classBudget N,
    v.base+m,count,u.tmp,A,u.costs.1,u.costs.2,u.out]

noncomputable def columns :=
  Assn.list u.src (EntryScan.names G.src) * Assn.list u.dst (EntryScan.names G.dst) *
  Assn.list u.src' (EntryScan.names H.src) * Assn.list u.dst' (EntryScan.names H.dst) *
  Assn.list u.roots (column n X.roots) * Assn.list u.roots' (column r Y.roots) *
  (negCosts a u.costs).mem

noncomputable def fixed (W : ℕ) := columns X Y u a * (u.tmp ↦ 0) *
  Assn.free u.out (3*m) * Assn.free u.start (2^W-u.start)

noncomputable def active (W : ℕ) :=
  fixed X Y u a W *
  (Assn.list (v.base+m) (TrialDraw.classes τ.2) *
   Assn.list v.mask (CentroidRoots.bits (selected G m)).toList *
   Assn.list (v.mask+m) (CentroidRoots.bits (selected H m)).toList *
   (negCosts (perturb a N τ.1) (v.first m)).mem)

noncomputable def done (W : ℕ) (result : Option (Certified (Fin m))) (last : ℕ) :=
  columns X Y u a *
  (negCosts (perturb a N τ.1) (v.first m)).mem *
  (u.tmp ↦ status result) * Assn.list (v.base+m) (TrialDraw.classes τ.2) *
  Assn.list u.out (buffer A result) * Assn.free last (2^W-last)

noncomputable def bodySpec (count W d j : ℕ) (result : Option (Certified (Fin m))) :=
  trialSpec X Y (negCosts (perturb a N τ.1) (v.first m)) a u.costs A
    (TrialDraw.classes τ.2) count result W d j

theorem flat_active : Flat (active X Y v u a τ W) := by
  unfold active fixed columns CostBuffer.mem
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list

variable (result : Option (Certified (Fin m)))

theorem body_pre (h : u.start ≤ frontier N d j) :
    active X Y v u a τ W ≤
      (bodySpec X Y v u a τ count W d j result).pre () (arguments (G := G) (H := H) (N := N) v u A count) := by
  intro b c hb
  simp only [bodySpec,trialSpec,Assn.iSup_apply]
  refine ⟨u.src,u.dst,v.mask,u.roots,u.src',u.dst',v.mask+m,u.roots',u.start,v.base+m,u.tmp,u.out,?_⟩
  simp only [mul_assoc,Assn.pure_mul_apply]
  refine ⟨⟨rfl,h⟩,?_⟩
  apply Eq.mp _ hb
  unfold active fixed columns
  apply congrArg (fun P : Assn => P b c)
  ac_rfl

theorem body_flat (args : List ℕ) (last : ℕ) :
    Flat ((bodySpec X Y v u a τ count W d j result).post () args last) := by
  dsimp only [bodySpec,trialSpec]
  repeat' (apply Flat.sup; intro)
  unfold CostBuffer.mem
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure

theorem body_post (last : ℕ) :
    (bodySpec X Y v u a τ count W d j result).post ()
      (arguments (G := G) (H := H) (N := N) v u A count) last ≤
      ⌜last ≤ frontier N d (j+3*count+6)⌝ * done X Y v u a τ W result last := by
  intro b c hb
  simp only [bodySpec,trialSpec,Assn.iSup_apply,mul_assoc,Assn.pure_mul_apply] at hb
  obtain ⟨i,j1,f1,r1,i2,j2,f2,r2,start,seed,tmp,out,⟨he,hl⟩,hr⟩ := hb
  simp only [arguments,negCosts,List.cons.injEq,true_and,and_true] at he
  rcases he with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine Assn.pure_mul_apply.mpr ⟨hl,?_⟩
  apply Eq.mp _ hr
  unfold done columns
  apply congrArg (fun P : Assn => P b c)
  ac_rfl

variable {M : ℕ} (w : Fin M → ℤ) (id : Fin m → Fin M)

noncomputable def retained :=
  input (-w) id v * Assn.list v.src (initial (selected G m)) *
    Assn.list v.src' (initial (selected H m)) * Assn.list v.base (TrialDraw.values τ.1)

theorem prepared (W : ℕ) :
    Assn.list v.base (TrialDraw.values τ.1 ++ TrialDraw.classes τ.2) *
      pairResult (-w) id true (selected G m) (selected H m) v N τ.1 * fixed X Y u (w ∘ id) W =
    active X Y v u (w ∘ id) τ W * retained (G := G) (H := H) v τ w id := by
  have he : scores (-w) id true = w ∘ id := by
    funext i
    simp [scores,Perturb.score]
  rw [pair_ready,he]
  unfold active retained
  ac_rfl

end GraphicMI.Ram.PriceLink
