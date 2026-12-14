module

public import GraphicMI.Ram.TrialDrawLaw
public import GraphicMI.Ram.PerturbRecords

/-!
# Preparing the mutable masks and negative costs of a trial

A source label can occur more than once. A split uses the very same
source addresses for its two copies but distinct perturbations. Each
output cost buffer consists of one sign and one magnitude column.
-/

@[expose] public section

namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep WordRAM.Std TrialDraw

structure Ptr where
  sg : ℕ
  sz : ℕ
  labels : ℕ
  base : ℕ
  src : ℕ
  src' : ℕ
  mask : ℕ
  dst : ℕ

variable {n m N b R w d u : ℕ} {p : Program}
  (a : Fin n → ℤ) (id : Fin m → Fin n) (flip : Bool)
  (X Y : Finset (Fin m)) (v : Ptr)

def Ptr.params (v : Ptr) (m N R : ℕ) (flip : Bool) :=
  [m,N,R,flip.toNat,v.sg,v.sz,v.labels,v.base,v.src,v.src',v.mask,v.dst]

def Ptr.first (v : Ptr) (m : ℕ) := (v.dst,v.dst+m)
def Ptr.second (v : Ptr) (m : ℕ) := (v.dst+m+m,v.dst+m+m+m)

def Ptr.Valid (v : Ptr) (m w : ℕ) :=
  v.mask+m+m < 2^w ∧ v.dst+m+m < 2^w

def input :=
  Assn.list v.sg (Perturb.signs a) * Assn.list v.sz (Perturb.mags a) *
    Assn.list v.labels (Perturb.indices id)

def initial (X : Finset (Fin m)) := (CentroidRoots.bits X).toList

@[simp] theorem initial_length : (initial X).length = m := by simp [initial]

def masks :=
  Assn.list v.mask (initial X) * Assn.list (v.mask+m) (initial Y)

def scores (i : Fin m) := Perturb.score flip (a (id i))

def pairInput :=
  input a id v * Assn.list v.src (initial X) * Assn.list v.src' (initial Y) *
    Assn.free v.mask (m+m) * Assn.free v.dst (m+m)

def splitInput :=
  input a id v * Assn.list v.src (initial X) * Assn.free v.mask (m+m) *
    Assn.free v.dst (m+m+m+m)

def pairResult (N : ℕ) (ξ : Fin m → Fin R) :=
  input a id v * Assn.list v.src (initial X) * Assn.list v.src' (initial Y) *
    masks X Y v * (negCosts (perturb (scores a id flip) N ξ) (v.first m)).mem

def splitResult (N : ℕ) (ξ : Fin m ⊕ Fin m → Fin R) :=
  let w := perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ
  input a id v * Assn.list v.src (initial X) * masks X X v *
    (negCosts (w ∘ Sum.inl) (v.first m)).mem * (negCosts (w ∘ Sum.inr) (v.second m)).mem

def spec (params : List ℕ) (base : ℕ) (xs : List ℕ) (before after : Assn) : Spec Unit where
  pre _ args := ⌜args = params⌝ * (Assn.list base xs * before)
  post _ args z := ⌜args = params ∧ z=0⌝ * (Assn.list base xs * after)

wram_def pair (make cp : ℕ) (m,N,R,flip,sg,sz,labels,base,x,y,mask,dst) {
  z := make(m,N,R,flip,sg,sz,labels,base,dst)
  z := cp(x,mask,m)
  z := cp(y,mask+m,m)
  return 0
}

wram_def split (make cp : ℕ) (m,N,R,flip,sg,sz,labels,base,x,y,mask,dst) {
  z := make(m,N,R,flip,sg,sz,labels,base,dst)
  z := make(m,N,R,flip,sg,sz,labels,base+m,dst+m+m)
  z := cp(x,mask,m)
  z := cp(x,mask+m,m)
  return 0
}

def splitOrder (m : ℕ) : Fin (m+m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm

theorem split_values (ξ : Fin m ⊕ Fin m → Fin R) :
    values (ξ ∘ splitOrder m) = Perturb.draws (ξ ∘ Sum.inl) ++ Perturb.draws (ξ ∘ Sum.inr) := by
  simpa only [Perturb.doubled,Equiv.sumCongr_refl,Equiv.trans_refl,Equiv.refl_apply,splitOrder,
    values,Perturb.draws,Function.comp_def] using
    Perturb.ofFn_doubled (Equiv.refl _) (fun i => (ξ i).val)

theorem free_two (j : ℕ) :
    Assn.free j (m+m) = Assn.list j (List.replicate m 0) *
      Assn.list (j+m) (List.replicate m 0) := Assn.free_add _ _ _

theorem free_four (j : ℕ) :
    Assn.free j (m+m+m+m) = Assn.list j (List.replicate m 0) *
      Assn.list (j+m) (List.replicate m 0) * Assn.list (j+m+m) (List.replicate m 0) *
      Assn.list (j+m+m+m) (List.replicate m 0) := by
  rw [Nat.add_assoc (m+m),Assn.free_add',free_two,free_two,← Nat.add_assoc,mul_assoc _ _ (Assn.list _ _)]

theorem first_eq (N : ℕ) (ξ : Fin m → Fin R) :
    (negCosts (perturb (scores a id flip) N ξ) (v.first m)).mem =
      Assn.list v.dst (Perturb.signs (Perturb.objective a id ξ flip N)) *
      Assn.list (v.dst+m) (Perturb.mags (Perturb.objective a id ξ flip N)) := rfl

def pairTime (m : ℕ) := 140*m+100
def splitTime (m : ℕ) := 240*m+140

variable {i make cp : ℕ}
  (hmake : p.procs[make]? = some Perturb.prepare) (hcp : p.procs[cp]? = some copy)
  (hN : 2 ≤ N) (ha : ∀ j, (a j).natAbs ≤ N^d) (hw : Perturb.width N b d ≤ w)
  (hv : v.Valid m w)

include hmake hcp hN ha hw hv

set_option maxHeartbeats 1400000 in
theorem pair_meets (hp : p.procs[i]? = some (pair make cp))
    (ξ : Fin m → Fin (perturbRange N b)) (ys : List ℕ) :
    Meets w p i ((spec (v.params m N (perturbRange N b) flip) v.base (values ξ ++ ys)
      (pairInput a id X Y v) (pairResult a id flip X Y v N ξ)).withCost fun _ _ => pairTime m) := by
  have hp' := Perturb.polynomial a id flip hmake hN ha ξ hw
  have hc := copy_meets (w := w) hcp
  have h1 := (Perturb.width_fits (b := b) hN (le_refl (N^d))).1.trans_le
    (Nat.pow_le_pow_right (by decide) hw)
  have hx := initial_length X
  have hy := initial_length Y
  have hm := hv.1
  have hr := List.length_replicate (n := m) (a := (0:ℕ))
  have hrnd : Assn.list v.base (values ξ ++ ys) =
      Assn.list v.base (Perturb.draws ξ) * Assn.list (v.base+m) ys := by
    rw [Assn.list_append,values_length]; rfl
  unfold Ptr.params
  sep_enter
  sep_apply hrnd
  sep_apply pairInput.eq_def a id X Y v
  sep_apply input.eq_def a id v
  sep_apply free_two (m := m) v.mask
  sep_apply free_two (m := m) v.dst
  sep_step from (List.replicate m 0,List.replicate m 0)
  sep_step from (initial X,List.replicate m 0)
  sep_step from (initial Y,List.replicate m 0)
  sep_apply hrnd.symm
  sep_apply (input.eq_def a id v).symm
  sep_apply (masks.eq_def X Y v).symm
  sep_apply (first_eq a id flip v N ξ).symm
  sep_apply (pairResult.eq_def a id flip X Y v N ξ).symm
  sep_run
  unfold pairTime
  omega

set_option maxHeartbeats 1800000 in
theorem split_meets (hp : p.procs[i]? = some (split make cp))
    (ξ : Fin m ⊕ Fin m → Fin (perturbRange N b)) (ys : List ℕ)
    (hbase : v.base+m < 2^w) :
    Meets w p i ((spec (v.params m N (perturbRange N b) flip) v.base
      (values (ξ ∘ splitOrder m) ++ ys)
      (splitInput a id X v) (splitResult a id flip X v N ξ)).withCost fun _ _ => splitTime m) := by
  let x := ξ ∘ Sum.inl
  let y := ξ ∘ Sum.inr
  have hp' := Perturb.polynomial a id flip hmake hN ha x hw
  have hc := copy_meets (w := w) hcp
  have h1 := (Perturb.width_fits (b := b) hN (le_refl (N^d))).1.trans_le
    (Nat.pow_le_pow_right (by decide) hw)
  have hx := initial_length X
  have hm := hv.1
  have hd := hv.2
  have hr := List.length_replicate (n := m) (a := (0:ℕ))
  have hrnd : Assn.list v.base (values (ξ ∘ splitOrder m) ++ ys) =
      Assn.list v.base (Perturb.draws x) * Assn.list (v.base+m) (Perturb.draws y) *
      Assn.list (v.base+m+m) ys := by
    rw [Assn.list_append,values_length,split_values,Assn.list_append,Perturb.draws_length,
      ←Nat.add_assoc]
  have hpost : splitResult a id flip X v N ξ =
      input a id v * Assn.list v.src (initial X) * masks X X v *
      (Assn.list v.dst (Perturb.signs (Perturb.objective a id x flip N)) *
       Assn.list (v.dst+m) (Perturb.mags (Perturb.objective a id x flip N))) *
      (Assn.list (v.dst+m+m) (Perturb.signs (Perturb.objective a id y flip N)) *
       Assn.list (v.dst+m+m+m) (Perturb.mags (Perturb.objective a id y flip N))) := rfl
  unfold Ptr.params
  sep_enter
  sep_apply hrnd
  sep_apply splitInput.eq_def a id X v
  sep_apply input.eq_def a id v
  sep_apply free_two (m := m) v.mask
  sep_apply free_four (m := m) v.dst
  sep_step from (List.replicate m 0,List.replicate m 0)
  clear hp'
  have hp' := Perturb.polynomial a id flip hmake hN ha y hw
  sep_step from (List.replicate m 0,List.replicate m 0)
  sep_step from (initial X,List.replicate m 0)
  sep_step from (initial X,List.replicate m 0)
  sep_apply hrnd.symm
  sep_apply (input.eq_def a id v).symm
  sep_apply (masks.eq_def X X v).symm
  sep_apply hpost.symm
  sep_run
  unfold splitTime
  omega

end GraphicMI.Ram.TrialSetup
