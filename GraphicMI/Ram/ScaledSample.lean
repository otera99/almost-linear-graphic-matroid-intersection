module

public import GraphicMI.Ram.ForestGuarantee
public import GraphicMI.Ram.OwnedFrame
public import GraphicMI.Ram.TrialSetupLayout

/-! Two service entry points for the same deterministic scaled solver.
The sampling prefix and the execution of the selected child inputs use
the same tape. All registers except the returned frontier are restored. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep TrialSetup

theorem TrialSetup.Owned.discard {W : ℕ} {hf : Heap} {st : State} {P R : Assn}
    (ho : Owned W hf (P * R) st) (hp : Flat P) : Owned W hf P st := by
  obtain ⟨_,⟨a,b,ca,cb,hab,rfl,_,ha,_⟩,hd,hin,hok⟩ := ho
  obtain rfl := hp ha
  have hd' := (Heap.disjoint_union_left.mp hd).1
  have h := (Heap.in_union hd).mp hin
  exact ⟨a,ha,hd',(Heap.in_union hd').mpr ⟨h.1.of_union_left,h.2⟩,(Heap.addrOk_union.mp hok).1⟩

namespace ScaledTrial

open CentroidRoots TrialDraw Sampling
open scoped ENNReal

structure Addr where
  src : ℕ
  dst : ℕ
  roots : ℕ
  src' : ℕ
  dst' : ℕ
  roots' : ℕ
  tmp : ℕ
  out : ℕ
  start : ℕ

def setupArgs : List Expr :=
  [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4,.reg 5,.reg 6,.reg 7,.reg 8,.reg 9,.reg 10,
    .reg 11,.reg 12,.reg 13,.reg 14,.reg 15]

def solveArgs : List Expr :=
  [.reg 16,.reg 17,.reg 18,.reg 19,.reg 20,.reg 21,.reg 22,.reg 23,.reg 24,.reg 25,
    .reg 26,.reg 27,.reg 28,.reg 29,.reg 30,.reg 31,.reg 32,.reg 33,.reg 34,.reg 35,
    .reg 36,.reg 37,.reg 38,.reg 39,.reg 40,.reg 41,.reg 42,.reg 43,.reg 44,.reg 45,
    .reg 46,.reg 47,.reg 48,.reg 49]

def sample (prep body : ℕ) : Stmt :=
  .seq (.call 50 prep setupArgs) (.seq (.call 50 body solveArgs) (.ret (.reg 50)))

def code (Q : Program) (c f : ℕ) :=
  [sample (f+2) (f+9),sample (f+3) (f+9)] ++
    (TrialSetup.block (f+2) ++ ForestRound.code Q c (f+9))

theorem parts {Q p : Program} {c f : ℕ} (hp : p.HasAt f (code Q c f)) :
    p.procs[f]? = some (sample (f+2) (f+9)) ∧
    p.procs[f+1]? = some (sample (f+3) (f+9)) ∧
    p.HasAt (f+2) (TrialSetup.block (f+2)) ∧
    p.HasAt (f+9) (ForestRound.code Q c (f+9)) := by
  have h : p.HasAt (f+2) (TrialSetup.block (f+2) ++ ForestRound.code Q c (f+9)) := tail_at hp
  exact ⟨hp.head,hp.get (i := 1) (by simp [code]),head_at h,tail_at h⟩

def endBound (N b A d j : ℕ) := frontier N d (j+3*(scaledRounds N b A-1+1))

structure Link (W upper : ℕ) (S : Spec Unit) (vs : List ℕ) (P active R : Assn)
    (output : ℕ → Assn) : Prop where
  prepared : P = active * R
  flat : Flat active
  pre : active ≤ S.pre () vs
  postFlat : ∀ y, Flat (S.post () vs y)
  post : ∀ {hf st y}, Owned W hf (S.post () vs y * R) st →
    y ≤ upper ∧ Owned W hf (output y) st

variable {W f h t m N n r T prep solve upper time : ℕ} {v : Ptr} {flip : Bool}
    {α : Type*} [Fintype α] {L : PrefixSampler α} {encode : α → List ℕ}
    {bill : Sampling.Cost} {P fixed active R : Assn} {post : ℕ → Assn} {Q : α → Assn}
    {p : Program} {S : Spec Unit} {vs : List ℕ} {τ : α}

def Run (W : ℕ) (p : Program) (f upper : ℕ) (vs : List ℕ) (P : Assn) (post : ℕ → Assn)
    (L : PrefixSampler α) (bill : Sampling.Cost) (τ : α) (time : ℕ) :=
  ∀ {st : State} {args : List Expr} {hf : Heap} {q : ℕ} {ω : Bits} (reg : ℕ),
    WordsOk W st → evalArgs W st args = some vs → Owned W hf P st →
    L.read (skipBits st.pos ω) = some (q,τ) →
    ∃ z k last, Runs W p ω (.call reg f args) st .normal z k ∧
      (k : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + ((time+argsSize args : ℕ) : ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs reg last ∧
      last ≤ upper ∧ Owned W hf (post last) z

theorem run {body : List Stmt}
    (hp : p.procs[f]? = some (sample prep solve))
    (hp' : p.HasAt solve body) (hd : ∀ s ∈ body, s.NoRand)
    (hm : Meets W (Padded.program solve body) solve (S.withCost fun _ _ => time))
    (hslots : v.base+h+t < 2^W) (hP : Flat P)
    (hsetup : Works W p prep v m N r flip n h t T L encode bill P Q)
    (heval : ∀ {st z : State}, z.regs = Function.update
        (startState (v.args m N r flip n h t ++ vs) st.mem st.pos).regs 50 0 →
      evalArgs W z solveArgs = some vs)
    (link : Link W upper S vs (Assn.list v.base (encode τ) * Q τ * fixed) active R post) :
    Run W p f upper (v.args m N r flip n h t ++ vs) (Assn.free v.base (h+t) * P * fixed)
      post L bill τ (T+time+100) := by
  intro st args hf q ω reg hw hargs ho hread
  let z := startState (v.args m N r flip n h t ++ vs) st.mem st.pos
  have hz : WordsOk W z := wordsOk_startState (evalArgs_lt hw.1 hw.2 hargs) hw.2
  obtain ⟨hf',hb,back⟩ := ho.split (Flat.mul (Flat.free _ _) hP)
  have hready : Owned W (hf'.union hf) (Assn.free v.base (h+t) * P) z := hb
  have hvs : evalArgs W z setupArgs = some (v.args m N r flip n h t) := rfl
  obtain ⟨y,k₁,h₁,hk₁,hpos,hy,hy'⟩ := (hsetup.run 50 hz hvs hslots hready hread).bound
  have hbefore := back hy'
  rw [link.prepared] at hbefore
  obtain ⟨hf'',hpre,restore⟩ := hbefore.split link.flat
  obtain ⟨z',k₂,last,h₂,hpos',hregs,hk₂,hpost⟩ := Owned.call_at (x := ()) 50 ω hp' hd hm
    (Runs.wordsOk h₁ hz).1 (heval (st := st) hy) (hpre.mono link.pre) link.postFlat
  obtain ⟨hl,hfinal⟩ := link.post (restore hpost)
  have hret : Runs W p ω (.ret (.reg 50)) z' (.returned last) z' 2 := by
    refine runs_ret_iff.mpr ⟨last,?_,rfl,rfl,rfl⟩
    simp [Expr.eval,hregs]
  have he : Runs W p ω (sample prep solve) z (.returned last) z' (k₁+(k₂+2+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,hret,rfl⟩),rfl⟩)
  refine ⟨{z' with regs := Function.update st.regs reg last},_,last,
    runs_call_iff.mpr ⟨_,_,_,_,_,hargs,hp,he,rfl,rfl,rfl⟩,?_,hpos'.trans hpos,rfl,hl,hfinal⟩
  rw [show argsSize setupArgs = 16 by rfl] at hk₁
  rw [show argsSize solveArgs = 34 by rfl] at hk₂
  let other := argsSize args + (34+time+1)+5
  refine (Nat.cast_le.mpr (show _ ≤ k₁ + other by unfold other; omega)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hk₁ le_rfl).trans ?_
  rw [add_assoc,← Nat.cast_add]
  exact add_le_add le_rfl (Nat.cast_le.mpr (by unfold other; omega))

end ScaledTrial
end GraphicMI.Ram
