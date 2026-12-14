module

public import GraphicMI.Ram.PerturbWords
public import WordRAM.Std.Array

/-!
# Constructing the two cost columns for a flow trial

The label array may repeat original labels. This allows the two copies
in a split request to share their unperturbed score while using their
own independent draw. The loop writes exactly the signed negative of
the perturbed score, represented by contiguous sign and magnitude arrays.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb

open WordRAM WordRAM.Sep WordRAM.Std

wram_def prepare (m, nBound, range, flip, signs, sizes, labels, draws, dst) {
  for i in 0 .. m {
    j := mem[labels+i]
    x := mem[sizes+j]
    y := mem[draws+i]+1
    s := (mem[signs+j] == flip) + (x == 0)*flip
    mem[dst+i] := s
    mem[dst+m+i] := (nBound*range+1)*x + s*y - (1-s)*y
  }
  return 0
}

variable {m n N R A w : ℕ} (a : Fin n → ℤ) (id : Fin m → Fin n)
  (ξ : Fin m → Fin R) (flip : Bool)

def signs (a : Fin n → ℤ) := List.ofFn (fun i => sign (a i))
def mags (a : Fin n → ℤ) := List.ofFn (fun i => (a i).natAbs)
def indices := List.ofFn (fun i => (id i).val)
def draws := List.ofFn (fun i => (ξ i).val)

@[simp] theorem signs_length : (signs a).length = n := List.length_ofFn
@[simp] theorem mags_length : (mags a).length = n := List.length_ofFn
@[simp] theorem indices_length : (indices id).length = m := List.length_ofFn
@[simp] theorem draws_length : (draws ξ).length = m := List.length_ofFn

def objective (N : ℕ) (i : Fin m) : ℤ :=
  -perturb (fun j => score flip (a (id j))) N ξ i

theorem objective_eq (N : ℕ) (i : Fin m) :
    objective a id ξ flip N i = price N R (score flip (a (id i))) (ξ i) := rfl

theorem row (hN : 0 < N) (ha : ∀ j, (a j).natAbs ≤ A)
    (hw : bound N R A < 2^w) (i : ℕ) (hi : i < m) :
    let j := (indices id)[i]'(by simp [hi])
    let hj : j < n := by simp [j,indices]
    let x := (mags a)[j]'(by simp [hj])
    let y := (draws ξ)[i]'(by simp [hi])+1
    let s := bit flip ((signs a)[j]'(by simp [hj])) x
    let v := (N*R+1)*x
    let out := objective a id ξ flip N
    s ≤ 1 ∧ y < 2^w ∧ v < 2^w ∧ s*y < 2^w ∧ (1-s)*y < 2^w ∧ v+s*y < 2^w ∧
      s = (signs out)[i]'(by simp [hi]) ∧
      v+s*y - (1-s)*y = (mags out)[i]'(by simp [hi]) := by
  let e : Fin m := ⟨i,hi⟩
  have hf := fits flip (a (id e)) (ξ e) hN (ha _) hw
  have hs := words flip (a (id e)) (ξ e) hN
  simp only [indices,signs,mags,draws,List.getElem_ofFn,Fin.eta,objective_eq]
  exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2,hs⟩

def spec (N : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs,ys) args => ⨆ (sg : ℕ) (sz : ℕ) (ls : ℕ) (rnd : ℕ) (out : ℕ),
    ⌜args = [m,N,R,flip.toNat,sg,sz,ls,rnd,out] ∧ xs.length=m ∧ ys.length=m⌝ *
      Assn.list sg (signs a) * Assn.list sz (mags a) * Assn.list ls (indices id) *
      Assn.list rnd (draws ξ) * Assn.list out xs * Assn.list (out+m) ys
  post := fun _ args r => ⨆ (sg : ℕ) (sz : ℕ) (ls : ℕ) (rnd : ℕ) (out : ℕ),
    ⌜args = [m,N,R,flip.toNat,sg,sz,ls,rnd,out] ∧ r=0⌝ *
      Assn.list sg (signs a) * Assn.list sz (mags a) * Assn.list ls (indices id) *
      Assn.list rnd (draws ξ) * Assn.list out (signs (objective a id ξ flip N)) *
      Assn.list (out+m) (mags (objective a id ξ flip N))

set_option maxHeartbeats 1200000 in
theorem prepare_meets {p : Program} {f : ℕ} (hp : p.procs[f]? = some prepare)
    (hN : 0 < N) (ha : ∀ j, (a j).natAbs ≤ A) (hw : 1 < 2^w)
    (hscale : N*R+1 < 2^w) (hmax : bound N R A < 2^w) :
    Meets w p f ((spec a id ξ flip N).withCost fun _ _ => 100*m+30) := by
  let result := objective a id ξ flip N
  have hs := signs_length a
  have hm := mags_length a
  have hl := indices_length id
  have hd := draws_length ξ
  have hu := signs_length result
  have hv := mags_length result
  sep_enter ⟨xs,ys⟩
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[m,N,R,flip.toNat,sg,sz,ls,rnd,out,i,t.1,t.2.1,t.2.2.1,t.2.2.2], i ≤ m, 90*(m-i)+4,
      [Assn.list sg (signs a),Assn.list sz (mags a),Assn.list ls (indices id),
       Assn.list rnd (draws ξ),Assn.list out ((signs result).take i ++ xs.drop i),
       Assn.list (out+m) ((mags result).take i ++ ys.drop i)]⟩) with ⟨j₀,x₀,y₀,s₀⟩
  · have hj : (indices id)[i]'(by omega) < n := by simp [indices]
    have hf := row a id ξ flip hN ha hmax i hhi
    dsimp only [bit] at hf
    obtain ⟨hb,hy,hv',hs',ht',hu',hsg,hsz⟩ := hf
    have hf' : flip.toNat ≤ 1 := by cases flip <;> decide
    sep_run
    · apply set_take_append_drop (by omega) (by omega)
      subst_vars; exact hsg.symm
    · apply set_take_append_drop (by omega) (by omega)
      subst_vars; exact hsz.symm
  · sep_run
    · exact take_append_drop_eq hu.le h.le
    · exact take_append_drop_eq hv.le h_1.le

theorem polynomial {p : Program} {f b d : ℕ} (hp : p.procs[f]? = some prepare)
    (hN : 2 ≤ N) (ha : ∀ j, (a j).natAbs ≤ N^d)
    (ξ : Fin m → Fin (perturbRange N b)) (hw : width N b d ≤ w) :
    Meets w p f ((spec a id ξ flip N).withCost fun _ _ => 100*m+30) := by
  obtain ⟨hu,hv,ht⟩ := width_fits (b := b) hN (le_refl (N^d))
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  exact prepare_meets a id ξ flip hp (by omega) ha (hu.trans_le h) (hv.trans_le h) (ht.trans_le h)

end GraphicMI.Ram.Perturb
