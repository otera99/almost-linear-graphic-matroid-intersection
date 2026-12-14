module

public import GraphicMI.Ram.FreshCode

/-!
# Framed sequential composition of two possibly random recursive calls

No assumption about equality or disjointness of the two logical edge
sets is used here. The left call frames the right input and the right
call frames the left certificate.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep TrialSetup
open scoped ENNReal

def job (w : ℕ) (P L : Assn) (base dst k : ℕ) :=
  P * L * tail w base * Assn.free dst (2*k)

def work (w : ℕ) (P L R : Assn) (base ans dst k l : ℕ) :=
  P * L * R * tail w base * (ans ↦ 0) * Assn.free dst (2*(k+l))

def result (w : ℕ) (P : Assn) (ans a : ℕ) (Z : Assn) (y : ℕ) :=
  P * tail w y * (ans ↦ a) * Z

variable {w f recur merge : ℕ} {p : Program} {σ : Bits}
    {P L R U V : Assn} {env mode m k l x y n r c d base ans dst : ℕ}
    {a b qL qR j h : ℕ} {TL TR : ℝ≥0∞}

theorem job_flat (hp : Flat P) (hl : Flat L) : Flat (job w P L base dst k) :=
  Flat.mul (Flat.mul (Flat.mul hp hl) (Flat.free _ _)) (Flat.free _ _)

def expanded (env mode m k l x y n r c d base ans dst : ℕ) :=
  [env,mode,m,k,l,x,y,n,r,c,d,base,ans,dst,dst+2*k]

theorem worker_cost {u v z : ℕ} (h₁ : (u:ℝ≥0∞) ≤ TL + argsSize leftArgs)
    (h₂ : (v:ℝ≥0∞) ≤ TR + argsSize rightArgs)
    (h₃ : (z:ℝ≥0∞) + 1 ≤ ((48:ℕ):ℝ≥0∞)+1 + ((argsSize endArgs+4:ℕ):ℝ≥0∞)) :
    ((u+(v+z+1)+1:ℕ):ℝ≥0∞)+1 ≤ TL+TR+79 := by
  rw [show argsSize leftArgs = 8 by rfl] at h₁
  rw [show argsSize rightArgs = 8 by rfl] at h₂
  rw [show argsSize endArgs = 8 by rfl] at h₃
  calc
    _ = (u:ℝ≥0∞)+(v:ℝ≥0∞)+(z+1:ℝ≥0∞)+1+1 := by push_cast; ac_rfl
    _ ≤ _ := (add_le_add_left (add_le_add_left (add_le_add (add_le_add h₁ h₂) h₃) 1) 1).trans_eq
      (by norm_num; ring)

set_option maxHeartbeats 900000 in
theorem worker_call (hp : p.procs[f]? = some (worker recur merge))
    (hm : p.procs[merge]? = some putNode) (hw : 1 < 2^w)
    (hP : Flat P) (hl : Flat L) (hr : Flat R)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : mode ≠ 0 → c+d ≤ m)
    (hL : Call w p recur [env,k,m,x,n,base,dst,c] σ qL TL
      (job w P L base dst k) (· ≤ j) (result w P base a U))
    (hR : ∀ u ≤ j, Call w p recur [env,l,m,y,r,u,dst+2*k,d]
      (skipBits qL σ) qR TR (job w P R u (dst+2*k) l) (· ≤ h) (result w P u b V)) :
    Call w p f (expanded env mode m k l x y n r c d base ans dst) σ (qL+qR) (TL+TR+79)
      (work w P L R base ans dst k l) (· ≤ h)
      (result w P ans (Child.verdict mode m c d a b) (U*V)) := by
  apply call hp
  intro st hf ω hst hreg ho hσ
  let F := R * (ans ↦ 0) * Assn.free (dst+2*k) (2*l)
  have he : work w P L R base ans dst k l = job w P L base dst k * F := by
    unfold work job F
    rw [Nat.mul_add,Assn.free_add']
    ac_rfl
  rw [he] at ho
  have hv : evalArgs w st leftArgs = some [env,k,m,x,n,base,dst,c] := by
    simp only [leftArgs,evalArgs,Expr.eval,hreg]
    rfl
  obtain ⟨s,u,z,h₁,hu,hs,hz,hj,ho₁⟩ :=
    (hL.frame (job_flat hP hl) F) 15 hst hv ho hσ
  let F' := (base ↦ a) * U * (ans ↦ 0)
  have he' : result w P base a U z * F = job w P R z (dst+2*k) l * F' := by
    unfold result job F F'
    ac_rfl
  simp only [he'] at ho₁
  have hv' : evalArgs w s rightArgs = some [env,l,m,y,r,z,dst+2*k,d] := by
    simp only [rightArgs,evalArgs,Expr.eval,hz,hreg]
    rfl
  have hs' : skipBits s.pos ω = skipBits qL σ := by rw [hs,←offset_add,hσ]
  obtain ⟨t,v,z',h₂,hv,ht,hz',hh,ho₂⟩ :=
    ((@hR z hj).frame (job_flat hP hr) F') 16 (h₁.wordsOk hst).1 hv' ho₁ hs'
  let F'' := P * tail w z' * (U*V)
  have he'' : result w P z b V z' * F' = (ans ↦ 0) * (base ↦ a) * (z ↦ b) * F'' := by
    unfold result F' F''
    ac_rfl
  simp only [he''] at ho₂
  have hv'' : evalArgs w t endArgs = some [mode,m,c,d,ans,base,z,z'] := by
    simp only [endArgs,evalArgs,Expr.eval,hz',hz,hreg]
    rfl
  have dm : Call w p merge [mode,m,c,d,ans,base,z,z'] (skipBits t.pos ω) 0 (↑(48:ℕ)+1)
      ((ans ↦ 0) * (base ↦ a) * (z ↦ b)) (· = z')
      (fun _ => ans ↦ Child.verdict mode m c d a b) := deterministic hm
    (putNode_meets hw hm mode m c d ans base z z' a b ha hb hc)
    (by wram_no_rand) (by simp [putNode,Stmt.CallsIn]) (Flat.cell _ _)
  obtain ⟨t',v',z'',h₃,hv',ht',he,ho₃⟩ :=
    return_call (dm.frame (Flat.mul (Flat.mul (Flat.cell _ _) (Flat.cell _ _)) (Flat.cell _ _)) F'')
      17 (h₂.wordsOk (h₁.wordsOk hst).1).1 hv'' ho₂ rfl
  subst z''
  refine ⟨t',_,z',runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,h₃,rfl⟩),rfl⟩),
    worker_cost hu hv hv',by rw [ht',ht,hs,Nat.add_zero,Nat.add_assoc],hh,ho₃.mono (le_of_eq ?_)⟩
  unfold result F''
  ac_rfl

end GraphicMI.Ram.Fresh.Driver
