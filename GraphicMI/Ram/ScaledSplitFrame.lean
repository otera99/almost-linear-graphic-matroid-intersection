module

public import GraphicMI.Ram.ScaledSample

/-! The split entry consumes the initial forest masks, uses the original
labels for perturbations, and passes those same labels to both children. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Split
open WordRAM WordRAM.Sep CentroidRoots TrialSetup TrialDraw ForestRound Project

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {m n M N W d j g q R : ℕ} {G : LGraph (Fin n) (Fin m)}
    (X : Source G N)
    (v : Ptr) (u : Addr) (a : Fin M → ℤ) (id : Fin m → Fin M) (flip : Bool)
    (ξ : Fin m ⊕ Fin m → Fin R) (draws : List ℕ)

noncomputable def args (k l count : ℕ) :=
  [m,n,n,levels N,(selected G m).card,(selected G m).card,k,l,N,
    u.src,u.dst,v.mask,u.roots,u.src,u.dst,v.mask+m,u.roots,
    (v.first m).1,(v.first m).2,(v.second m).1,(v.second m).2,u.start,classBudget N,
    Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,v.base+(m+m),count,
    2*l*classBudget N,u.tmp,1,v.labels,u.out]

noncomputable def columns :=
  Assn.list u.src (EntryScan.names G.src) * Assn.list u.dst (EntryScan.names G.dst) *
  Assn.list u.roots (column n X.roots)

noncomputable def fixed (W : ℕ) :=
  columns X u * (u.tmp ↦ 0) * Assn.free u.out (Child.bothSpace m) * Assn.free u.start (2^W-u.start)

noncomputable def live :=
  Assn.list (v.base+(m+m)) draws *
  (negCosts ((perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ) ∘ Sum.inl) (v.first m)).mem *
  (negCosts ((perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ) ∘ Sum.inr) (v.second m)).mem

noncomputable def active (W : ℕ) :=
  fixed X u W * live (N := N) v a id flip ξ draws *
  Assn.list v.mask (initial (selected G m)) * Assn.list (v.mask+m) (initial (selected G m)) *
  Assn.list v.labels (Perturb.indices id)

def profits :=
  Assn.list v.sg (Perturb.signs a) * Assn.list v.sz (Perturb.mags a)

noncomputable def retained :=
  profits v a * Assn.list v.src (initial (selected G m)) *
  Assn.list v.base (values (ξ ∘ splitOrder m))

variable (I B : Finset (Fin m)) (T U : ℕ → Finset (Fin m)) (xs : List ℕ)

noncomputable def output (W last : ℕ) :=
  profits v a * Child.both G G I B (fun i => (id i).val) u.out * Assn.free last (2^W-last)

theorem link {k l count : ℕ}
    (ht : T 0 = selected G m) (hu : U 0 = selected G m)
    (hs : u.start ≤ frontier N d j) (ho : u.out+Child.bothSpace m < 2^W) :
    Link W (frontier N d (j+3*(count+1)))
      (deliverSplitSpec X (negCosts ((perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ) ∘ Sum.inl) (v.first m))
        (negCosts ((perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ) ∘ Sum.inr) (v.second m)) k l draws (2*l*classBudget N)
        T U (fun i => (id i).val) I B g q xs W d j count)
      (args (G := G) (N := N) v u k l count)
      (Assn.list v.base (values (ξ ∘ splitOrder m) ++ draws) *
       splitResult a id flip (selected G m) v N ξ * fixed X u W)
      (active X v u a id flip ξ draws W)
      (retained (G := G) v a ξ)
      (output (G := G) v u a id I B W) := by
  constructor
  · rw [split_ready]
    unfold active live retained profits input initial
    ac_rfl
  · unfold active fixed columns live CostBuffer.mem
    repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list
  · intro b c hb
    simp only [deliverSplitSpec,Assn.iSup_apply,ht,hu]
    refine ⟨u.src,u.dst,v.mask,u.roots,v.mask+m,u.start,v.base+(m+m),u.tmp,v.labels,u.out,?_⟩
    simp only [mul_assoc,Assn.pure_mul_apply,args,negCosts]
    refine ⟨⟨trivial,hs,ho⟩,?_⟩
    apply Eq.mp _ hb
    unfold active fixed columns live initial Perturb.indices Child.data
    apply congrArg (fun P : Assn => P b c)
    ac_rfl
  · intro last
    dsimp only [deliverSplitSpec]
    repeat' (apply Flat.sup; intro)
    unfold CostBuffer.mem Child.both Child.ready Child.initialized Child.rootsAt
    repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
      (apply Flat.sup; intro)
  · intro hf st last hh
    obtain ⟨b,⟨h₁,h₂,c₁,c₂,hd,hb,hc,h₁',h₂'⟩,rest⟩ := hh
    simp only [deliverSplitSpec,Assn.iSup_apply,mul_assoc,Assn.pure_mul_apply] at h₁'
    obtain ⟨s,t,f,r,f',start,seed,tmp,labels,out,info,⟨he,hl,_⟩,hr⟩ := h₁'
    simp only [args,negCosts,mul_assoc,List.cons.injEq,true_and,and_true] at he
    rcases he with ⟨rfl,rfl,rfl,rfl,_,_,rfl,_,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨hl,?_⟩
    let restHeap := columns X u * live (N := N) v a id flip ξ draws *
      Assn.list v.mask (initial (T (count+1))) * Assn.list (v.mask+m) (initial (U (count+1))) *
      (u.tmp ↦ info) * (info ↦ g) * (info+1 ↦ q) *
      Assn.list (info+2+pad m N+pad m N+pad m N) xs *
      Assn.list v.labels (Perturb.indices id) *
      Assn.list v.src (initial (selected G m)) *
      Assn.list v.base (values (ξ ∘ splitOrder m))
    apply Owned.discard (R := restHeap)
    · refine ⟨b,?_,rest⟩
      have combine {P Q : Assn} (x : P h₁ c₁) (y : Q h₂ c₂) : (P * Q) b 0 :=
        ⟨_,_,_,_,hd,hb,hc,x,y⟩
      apply Eq.mp _ (combine hr h₂')
      unfold output retained restHeap columns live initial Perturb.indices Child.data
      apply congrArg (fun P : Assn => P b 0)
      ac_rfl
    · unfold output profits Child.both Child.ready Child.initialized Child.rootsAt
      repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
        (apply Flat.sup; intro)

end GraphicMI.Ram.ScaledTrial.Split
