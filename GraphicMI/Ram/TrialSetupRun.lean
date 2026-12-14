module

public import GraphicMI.Ram.TrialSetup
public import WordRAM.Wide.Pos

/-!
# Framed composition of coin draws with a deterministic subroutine

The frame may contain other parts of the graph, and is preserved at every
step. The deterministic subroutine may itself call many procedures. Only
the position-preservation property of that subroutine is used here.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep WordRAM.Std TrialDraw

variable {w n m a q r f t T : ℕ} {P Q : Assn} {hf : Heap} {st z : State} {ω : Bits}
  {p : Program} {args : List Expr} {vs xs : List ℕ}

/-- A zero-credit heap assertion alongside a disjoint preserved frame. -/
def Owned (w : ℕ) (hf : Heap) (P : Assn) (st : State) :=
  ∃ h : Heap, P h 0 ∧ h.Disjoint hf ∧ (h.union hf).In st.mem ∧ h.AddrOk w

theorem Owned.write (ho : Owned w hf (Assn.free a t * P) st)
    (hz : Wrote st z r a q t xs) (hlen : xs.length = t) (ha : a+t < 2^w) :
    Owned w hf (Assn.list a xs * P) z := by
  obtain ⟨_,⟨hx,hP,cx,cP,hdp,rfl,hc,hx0,hP0⟩,hd,hin,hok⟩ := ho
  have hdf := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  obtain ⟨h',hl,hd',hin',hok'⟩ := hz.frame hlen ha hx0
    (Heap.disjoint_union_right.mpr ⟨hdp,hdf.1⟩) hin
  have hdx := Heap.disjoint_union_right.mp hd'
  refine ⟨h'.union hP,⟨_,_,_,_,hdx.1,rfl,hc,hl,hP0⟩,Heap.disjoint_union_left.mpr ⟨hdx.2,hdf.2⟩,
    by rwa [Heap.union_assoc],Heap.addrOk_union.mpr ⟨hok',(Heap.addrOk_union.mp hok).2⟩⟩

def Flat (P : Assn) := ∀ {h : Heap} {c : ℤ}, P h c → c = 0

theorem Flat.mul (hP : Flat P) (hQ : Flat Q) : Flat (P * Q) := by
  rintro h c ⟨_,_,_,_,_,_,rfl,h₁,h₂⟩
  rw [hP h₁,hQ h₂,add_zero]

theorem Flat.list (j : ℕ) (ys : List ℕ) : Flat (Assn.list j ys) :=
  fun h => Assn.list_credits h

theorem Flat.pure (φ : Prop) : Flat ⌜φ⌝ := fun h => h.2.2

theorem Owned.call {α : Type*} {S : Spec α} {x : α}
    (r : ℕ) (ω : Bits)
    (hm : Meets w p f (S.withCost fun _ _ => T)) (hp : Wide.KeepsPos w p f)
    (hw : WordsOk w st) (hvs : evalArgs w st args = some vs)
    (ho : Owned w hf (S.pre x vs) st) (hQ : ∀ y, Flat (S.post x vs y)) :
    ∃ z k y, Runs w p ω (.call r f args) st .normal z k ∧
      z.pos = st.pos ∧ z.regs = Function.update st.regs r y ∧
      k ≤ argsSize args + T + 1 ∧ Owned w hf (S.post x vs y) z := by
  obtain ⟨h,hP,hd,hin,hok⟩ := ho
  obtain ⟨body,haddr,htri⟩ := hm
  obtain ⟨body',haddr',hkeep⟩ := hp
  obtain rfl : body = body' := Option.some.inj (haddr.symm.trans haddr')
  obtain ⟨o,z,k,_,_,hr,hpost,hd',hin',hok',hk⟩ := htri x vs
    (startState vs st.mem st.pos) ω h hf T (Assn.pure_mul_apply.mpr ⟨rfl,
      Assn.mul_credits_apply.mpr (by rw [sub_self]; exact hP)⟩) hd hin hok
    (wordsOk_startState (evalArgs_lt hw.1 hw.2 hvs) hw.2)
  obtain ⟨ho,hg,co,cg,hdg,rfl,rfl,hown,hgc⟩ := hpost
  have hc := hQ o.value hown
  change 0 ≤ cg at hgc
  have hd₁ := (Heap.disjoint_union_left.mp hd').1
  obtain ⟨hi,hi'⟩ := (Heap.in_union hd').mp hin'
  refine ⟨{z with regs := Function.update st.regs r o.value},argsSize args+k+1,o.value,
    runs_call_iff.mpr ⟨vs,_,_,_,_,hvs,haddr,hr,rfl,rfl,rfl⟩,hkeep ω (startState vs st.mem st.pos) o z k hr,rfl,by omega,
    ho,by rwa [←hc],hd₁,(Heap.in_union hd₁).mpr ⟨((Heap.in_union hdg).mp hi).1,hi'⟩,
    (Heap.addrOk_union.mp hok').1⟩

theorem Owned.setup (r : ℕ) (ω : Bits)
    (hm : Meets w p f ((spec vs a xs P Q).withCost fun _ _ => T))
    (hp : Wide.KeepsPos w p f) (hw : WordsOk w st)
    (hvs : evalArgs w st args = some vs)
    (ho : Owned w hf (Assn.list a xs * P) st) (hQ : Flat Q) :
    ∃ z k, Runs w p ω (.call r f args) st .normal z k ∧
      z.pos = st.pos ∧ z.regs = Function.update st.regs r 0 ∧
      k ≤ argsSize args + T + 1 ∧ Owned w hf (Assn.list a xs * Q) z := by
  obtain ⟨h,hP,hd,hin,hok⟩ := ho
  obtain ⟨z,k,y,hr,hz,hy,hk,_,hh,hd',hin',hok'⟩ := Owned.call (x := ()) r ω hm hp hw hvs
    (hf := hf) ⟨h,Assn.pure_mul_apply.mpr ⟨rfl,hP⟩,hd,hin,hok⟩
    (fun _ => Flat.mul (Flat.pure _) (Flat.mul (Flat.list _ _) hQ))
  obtain ⟨⟨_,rfl⟩,hh'⟩ := Assn.pure_mul_apply.mp hh
  exact ⟨z,k,hr,hz,hy,hk,_,hh',hd',hin',hok'⟩

theorem pair_flat {N R : ℕ} (a : Fin n → ℤ) (id : Fin m → Fin n) (flip : Bool)
    (X Y : Finset (Fin m)) (v : Ptr) (ξ : Fin m → Fin R) :
    Flat (pairResult a id flip X Y v N ξ) := by
  unfold pairResult input masks CostBuffer.mem
  repeat first | apply Flat.mul | apply Flat.list

theorem split_flat {N R : ℕ} (a : Fin n → ℤ) (id : Fin m → Fin n) (flip : Bool)
    (X : Finset (Fin m)) (v : Ptr) (ξ : Fin m ⊕ Fin m → Fin R) :
    Flat (splitResult a id flip X v N ξ) := by
  dsimp only [splitResult,input,masks,CostBuffer.mem]
  repeat first | apply Flat.mul | apply Flat.list

theorem setup_keeps {make cp : ℕ} {s : Stmt}
    (hmake : p.procs[make]? = some Perturb.prepare) (hcp : p.procs[cp]? = some copy)
    (hp : p.procs[f]? = some s) (hs : s = pair make cp ∨ s = split make cp) :
    Wide.KeepsPos w p f := by
  let S : Set ℕ := {make,cp}
  have hc : ∀ i ∈ S, ∃ body, p.procs[i]? = some body ∧ body.NoRand ∧
      body.CallsIn (S ∪ ∅) := by
    intro i hi
    rcases hi with rfl | hi
    · exact ⟨Perturb.prepare,hmake,by wram_no_rand,by
        simp [Perturb.prepare,forRange,forUp,Stmt.CallsIn]⟩
    · obtain rfl : i = cp := hi
      exact ⟨copy,hcp,by wram_no_rand,by simp [copy,forRange,forUp,Stmt.CallsIn]⟩
  refine ⟨s,hp,?_⟩
  intro ω st o z k hr
  refine Wide.runs_keepsPos hc (fun _ h => h.elim) k ω _ _ _ _ hr ?_ ?_
  · rcases hs with rfl | rfl <;> wram_no_rand
  · rcases hs with rfl | rfl <;> simp [pair,split,Stmt.CallsIn,S]

end GraphicMI.Ram.TrialSetup
