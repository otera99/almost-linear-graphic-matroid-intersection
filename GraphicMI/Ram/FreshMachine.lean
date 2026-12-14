module

public import GraphicMI.Ram.FreshVerify

/-!
# Recursive service contract with time and address budgets

Each internal occurrence needs one answer cell and one complete node
allocation. Each leaf uses a single answer cell. The budget does not
depend on the values of any random symbols.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph Adaptive
open scoped ENNReal

structure Machine (N b A : ℕ) where
  w : ℕ
  d : ℕ
  s : Settings N b d w
  Q : Program
  c : ℕ
  p : Program
  f : ℕ
  sample : ℕ
  env : ℕ
  P : Assn
  M : ℕ
  D : ℕ
  J : ℕ
  B : ℕ
  T : ℝ≥0∞
  node : Node s A Q c p sample env P M D J B T
  instructions : p.HasAt f (code f sample)
  flat : Flat P
  width : 18 < 2^w
  room : frontier N D J < 2^w

variable {V E : Type*} {G : LGraph V E} {N b A k l m j : ℕ}
    (C : Machine N b A)

namespace Machine

def fuel (k : ℕ) := (k-1)*(C.B+1)+k

theorem fuel_split (hk : 2 ≤ k) :
    C.fuel k = 1+C.B+C.fuel (k/2)+C.fuel (k-k/2) := by
  have h : k-1=1+(k/2-1)+(k-k/2-1) := by omega
  unfold fuel
  rw [h,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem cell_le {a : ℕ} (h : a ≤ frontier N C.D j) :
    a+1 ≤ frontier N C.D (j+1) := by
  unfold frontier at *
  rw [Nat.succ_mul]
  have h₀ : 1 ≤ 2^(C.D*bits N) := Nat.one_le_two_pow
  omega

theorem fits {a : ℕ} (h : a ≤ frontier N C.D j) (hj : j ≤ C.J) : a < 2^C.w :=
  (h.trans (Nat.mul_le_mul_right _ hj)).trans_lt C.room

def scale : ℝ≥0∞ := C.T+300

def units (n m k : ℕ) := n*m+(2*k-1)

noncomputable def waiting (D : Local G N) (name : E → ℕ) (mp x : ℕ) :=
  ⨆ X : CentroidRoots.Source D.graph N, input X (name ∘ D.ix) mp x

theorem input_flat {r : ℕ} {H : LGraph (Fin r) (Fin m)} (X : CentroidRoots.Source H N)
    (id : Fin m → ℕ) (mp x : ℕ) : Flat (input X id mp x) := by
  dsimp only [input]
  repeat first | apply Flat.mul | apply Flat.cell | apply Flat.list

theorem waiting_flat (D : Local G N) (name : E → ℕ) (mp x : ℕ) :
    Flat (waiting D name mp x) := Flat.sup _ (fun _ => input_flat _ _ _ _)

theorem input_has {r : ℕ} {H : LGraph (Fin r) (Fin m)} (X : CentroidRoots.Source H N)
    (id : Fin m → ℕ) (mp x : ℕ) : Has (input X id mp x) (x+3*mp) m :=
  ((has _ _).right _).left _

theorem waiting_has (D : Local G N) (name : E → ℕ) (mp x : ℕ) :
    Has (waiting D name mp x) (x+3*mp) D.m := by
  let h := fun X : CentroidRoots.Source D.graph N => input_has X (name ∘ D.ix) mp x
  refine ⟨⨆ X, (h X).choose,?_⟩
  rw [Assn.mul_iSup]
  exact congrArg iSup (funext fun X => (h X).choose_spec)

def Serves (D : Local G N) (name : E → ℕ) (k : ℕ)
    (σ : Bits) (q : ℕ) (t : ℝ≥0∞) (z : Option (G.Blocks k D.edges)) :=
  ∀ {mp x dst base j : ℕ}, D.m ≤ mp → mp ≤ N → x+Child.space mp < 2^C.w →
    dst+2*k < 2^C.w → base ≤ frontier N C.D j → j+C.fuel k ≤ C.J →
    Call C.w C.p C.f [C.env,k,mp,x,D.n,base,dst,D.m] σ q t
      (job C.w C.P (waiting D name mp x) base dst k)
      (· ≤ frontier N C.D (j+C.fuel k))
      (result C.w C.P base (Child.status z) (receipt name dst z))

theorem serve (D : Local G N) (name : E → ℕ) {σ : Bits} {q : ℕ} {t : ℝ≥0∞}
    {z : Option (G.Blocks k D.edges)}
    (h : ∀ {mp x dst base j : ℕ}, D.m ≤ mp → mp ≤ N → x+Child.space mp < 2^C.w →
      dst+2*k < 2^C.w → base ≤ frontier N C.D j → j+C.fuel k ≤ C.J →
      ∀ X : CentroidRoots.Source D.graph N,
      Call C.w C.p C.f [C.env,k,mp,x,D.n,base,dst,D.m] σ q t
        (job C.w C.P (input X (name ∘ D.ix) mp x) base dst k)
        (· ≤ frontier N C.D (j+C.fuel k))
        (result C.w C.P base (Child.status z) (receipt name dst z))) :
    C.Serves D name k σ q t z := by
  intro mp x dst base j hm hn hx hd hb hj st args hf ω r hw hv ho he
  unfold job waiting at ho
  rw [Assn.mul_iSup,Assn.iSup_mul,Assn.iSup_mul] at ho
  obtain ⟨X,hX⟩ := extract ho
  exact h hm hn hx hd hb hj X r hw hv hX he

end Machine
end GraphicMI.Ram.Fresh.Driver
