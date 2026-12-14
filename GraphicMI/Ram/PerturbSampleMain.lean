module

public import GraphicMI.Ram.PerturbSample
public import WordRAM.Wide.Pos

/-! A RAM entry that samples first, then computes the signed costs. -/

@[expose] public section
namespace GraphicMI.Ram.Perturb.Sampled

open WordRAM WordRAM.Sep

/-- The dyadic alphabet allows the bound and modulus to share a register. -/
def regs : SampleRegs := ⟨1,1,3,0,2,by decide,by
  intro i hi
  rcases hi with rfl | rfl | rfl <;> decide⟩

def setup : Stmt :=
  .seq (.assign 1 (.load (.const 3))) (.assign 2 (.bin .add (.reg 0) (.load (.const 1))))

def finish : Stmt := .seq (.call 0 1 [.reg 0]) (.ret (.reg 0))

def entry : Stmt := .seq setup (.seq regs.fill finish)

def prog : Program := ⟨[entry,Signed.main 2,prepare]⟩

variable {n m N R w : ℕ} (a : Fin n → ℤ) (id : Fin m → Fin n) (flip : Bool)
  (ξ : Fin m → Fin R) (ω : Bits)

def input (N R : ℕ) := [n,m,N,R,flip.toNat] ++ signs a ++ mags a ++ indices id

@[simp] theorem input_length (N R : ℕ) : (input a id flip N R).length = 5+n+n+m := by
  simp [input]; omega

theorem finish_position : Wide.KeepsPosS w prog finish := by
  let S : Set ℕ := {1,2}
  have hc : ∀ f ∈ S, ∃ body, prog.procs[f]? = some body ∧ body.NoRand ∧
      body.CallsIn (S ∪ ∅) := by
    intro f hf
    rcases hf with rfl | hf
    · exact ⟨Signed.main 2,rfl,by wram_no_rand,by simp [Signed.main,Stmt.CallsIn,S]⟩
    · obtain rfl : f = 2 := hf
      exact ⟨prepare,rfl,by wram_no_rand,by simp [prepare,forRange,forUp,Stmt.CallsIn]⟩
  intro ω st o z k hr
  exact Wide.runs_keepsPos hc (fun _ h => h.elim) k ω _ _ _ _ hr
    (by wram_no_rand) (by simp [finish,Stmt.CallsIn,S])

theorem finish_runs {xs ys : List ℕ} {extra T : ℕ} {st : State}
    (ht : Meets w prog 1 (inputSpec xs extra ys T))
    (hs : xs.length + extra < 2^w) (hw : ∀ x ∈ xs, x < 2^w)
    (hreg : st.regs 0 = xs.length) (hmem : ListAt st.mem 0 xs) (hz : ZeroFrom st.mem xs.length) :
    ∃ z t, Runs w prog ω finish st (.returned ys.length) z t ∧
      t ≤ T+5 ∧ ListAt z.mem 0 ys ∧ z.pos = st.pos := by
  have hwords : ∀ j, st.mem j < 2^w := by
    intro j
    by_cases hj : j < xs.length
    · simpa [hmem j hj] using (show st.mem (0+j) < 2^w by
        rw [hmem j hj]; exact hw _ (List.getElem_mem hj))
    · rw [hz _ (by omega)]
      exact Nat.two_pow_pos _
  have hh : ListAt st.mem 0 (xs ++ List.replicate extra 0) :=
    listAt_append.mpr ⟨hmem,hz.listAt_replicate (by omega)⟩
  obtain ⟨heap,hl,hin,hok⟩ := Assn.exists_list_of_listAt (w := w) hh (by simp; omega)
  have pre : (inputSpec xs extra ys T).pre () [xs.length] heap T :=
    Assn.pure_credits_apply.mpr ⟨rfl,by rw [sub_self]; exact hl⟩
  have contract := ht.meetsContract (fun _ _ _ =>
    (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)) () heap T
  obtain ⟨z,k,v,hr,⟨⟨_,_,post,hst⟩,_⟩,hv,_,hk⟩ :=
    runs_call_of_meetsContract (r := 0) (args := [.reg 0]) (st := st) (vs := [xs.length])
      contract (by simp [evalArgs,Expr.eval,hreg]) (by simp; omega) ⟨pre,hin,hok,hwords⟩ ω
  obtain ⟨_,_,_,_,hd,rfl,_,hc,_⟩ := post
  obtain ⟨rfl,hout⟩ := Assn.pure_mul_apply.mp hc
  have hh' : Runs w prog ω finish st (.returned ys.length) z (k+2+1) :=
    runs_seq_iff.mpr (.inr ⟨z,k,2,hr,runs_ret_iff.mpr ⟨ys.length,
      by simp [Expr.eval,hv],rfl,rfl,rfl⟩,rfl⟩)
  change k ≤ 1+0+(T:ℤ).toNat+1 at hk
  exact ⟨z,_,hh',by omega,Assn.listAt_of_list hout ((Heap.in_union hd).mp hst).1,
    finish_position ω _ _ _ _ hh'⟩

theorem setup_runs (he : 2 ^ Nat.clog 2 R = R) (pos : ℕ)
    (hs : (input a id flip N R).length + m < 2^w) :
    let xs := input a id flip N R
    ∃ z, Runs w prog ω setup (startState [xs.length] (initMem xs) pos) .normal z 9 ∧
      z.pos = pos ∧ z.mem = initMem xs ∧ regs.Inputs z R xs.length m := by
  let xs := input a id flip N R
  let st := startState [xs.length] (initMem xs) pos
  let u := {st with regs := Function.update st.regs 1 R}
  let z := {u with regs := Function.update u.regs 2 (xs.length+m)}
  have hw : 3 < 2^w := by rw [input_length] at hs; omega
  have h3 : st.mem 3 = R := by simp [st,startState,initMem,xs,input]
  have h1 : u.mem 1 = m := by simp [u,st,startState,initMem,xs,input]
  have hv : u.regs 0 = xs.length := by simp [u,st,startState]
  have hr : Runs w prog ω setup st .normal z 9 := by
    refine runs_seq_iff.mpr (.inr ⟨u,3,5,?_,?_,rfl⟩)
    · exact runs_assign_iff.mpr ⟨R,by simp [Expr.eval,hw,h3],rfl,rfl,rfl⟩
    · exact runs_assign_iff.mpr ⟨xs.length+m,by
        simp [Expr.eval,BinOp.eval,h1,hv,show 1 < 2^w by omega,
          show xs.length+m < 2^w from hs],rfl,rfl,rfl⟩
  exact ⟨z,hr,rfl,rfl,by simp [SampleRegs.Inputs,regs,z,he,u,st,startState,xs]⟩


theorem prepared {z u : State}
    (hu : u.mem = initMem (input a id flip N R))
    (hp : regs.Post u z (input a id flip N R).length (m*w) ξ)
    (hd : ListAt z.mem (input a id flip N R).length (draws ξ)) :
    let xs := Signed.input a id ξ flip N
    z.regs 0 = xs.length ∧ ListAt z.mem 0 xs ∧ ZeroFrom z.mem xs.length := by
  let xs := input a id flip N R
  have ht : Signed.input a id ξ flip N = xs ++ draws ξ := rfl
  have hlen : (Signed.input a id ξ flip N).length = xs.length + m := by
    rw [ht,List.length_append,draws_length]
  dsimp only
  rw [hlen]
  refine ⟨hp.2.1,?_,?_⟩
  · rw [ht,listAt_append,zero_add]
    refine ⟨?_,hd⟩
    intro i hi
    rw [hp.2.2.2.2 _ (.inl (by rwa [zero_add])),hu]
    exact listAt_initMem xs i hi
  · intro i hi
    rw [hp.2.2.2.2 _ (.inr hi),hu]
    exact zeroFrom_initMem xs i (by omega)

variable {E : Type*} [Fintype E] [DecidableEq E] (order : Fin m ≃ E)
  [NeZero R] (h : Nat.clog 2 R ≤ w)

/-- The reading and pricing run consecutively and leave the exact
remaining position available to the subsequent update choices. -/
theorem entry_runs (he : 2 ^ Nat.clog 2 R = R) (pos : ℕ)
    (A : ℕ) (hN : 0 < N) (ha : ∀ i, (a i).natAbs ≤ A)
    (hscale : N*R+1 < 2^w) (hmax : bound N R A < 2^w)
    (hs : (input a id flip N R).length + m + (m+m) < 2^w)
    (hx : ∀ x ∈ Signed.input a id (sample order h (skipBits pos ω) ∘ order) flip N,
      x < 2^w) :
    let xs := input a id flip N R
    let ys := Signed.output a id (sample order h (skipBits pos ω) ∘ order) flip N
    ∃ z t, Runs w prog ω entry (startState [xs.length] (initMem xs) pos)
        (.returned ys.length) z t ∧
      t ≤ 134*m+140 ∧ ListAt z.mem 0 ys ∧ z.pos = pos + m*w := by
  let xs := input a id flip N R
  let x := sample order h (skipBits pos ω) ∘ order
  have hw : 1 < 2^w := by omega
  have hs' : (Signed.input a id x flip N).length + (m+m) < 2^w := by
    rwa [Signed.input_length,← input_length a id flip N R]
  obtain ⟨u,hr,hu,hm,hp⟩ := setup_runs (w := w) (N := N) a id flip ω he pos (by omega)
  obtain ⟨v,hv,hpost,hd⟩ := fill order h ω he regs prog hw hp (by omega)
  rw [hu] at hpost hd
  obtain ⟨hreg,hmem,hz⟩ := prepared a id flip x hm hpost hd
  have ht := Signed.main_meets_at a id x flip (p := prog) (f := 1) (g := 2) rfl rfl
    hN ha hs' hscale hmax
  obtain ⟨z,t,hfin,hcost,hout,hend⟩ := finish_runs ω ht hs' hx hreg hmem hz
  refine ⟨z,9+(34*m+4+t+1)+1,?_,by omega,hout,?_⟩
  · exact runs_seq_iff.mpr (.inr ⟨u,9,_,hr,
      runs_seq_iff.mpr (.inr ⟨v,_,t,hv,hfin,rfl⟩),rfl⟩)
  · rw [hend,hpost.1,hu]


variable {d b : ℕ}

local instance (N b : ℕ) : NeZero (perturbRange N b) :=
  ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

theorem sampler_fits (hN : 2 ≤ N) (hw : width N b d ≤ w) :
    Nat.clog 2 (perturbRange N b) ≤ w := by
  have hb := (width_fits (b := b) hN (le_refl (N^d))).2.2
  unfold bound at hb
  exact Nat.clog_le_of_le_pow ((show perturbRange N b ≤ 2^width N b d by omega).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw))

/-- The whole program, from the signed score and index arrays. No
random words are supplied as input. All tapes satisfy the time bound. -/
theorem runs (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (ha : ∀ i, (a i).natAbs ≤ N^d) (hw : width N b d ≤ w) :
    ∃ t, RunsTo w prog (input a id flip N (perturbRange N b)) ω
      (Signed.output a id (sample order (sampler_fits hN hw) ω ∘ order) flip N) t ∧
      t ≤ 134*m+142 := by
  let x := sample order (sampler_fits hN hw) ω ∘ order
  obtain ⟨hs,hx⟩ := Signed.program_fits a id flip x hN hn hm ha hw
  rw [Signed.input_length,← input_length a id flip N (perturbRange N b)] at hs
  obtain ⟨_,hv,hb⟩ := width_fits (b := b) hN (le_refl (N^d))
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hzero : skipBits 0 ω = ω := by funext i; simp [skipBits]
  have hrun := entry_runs a id flip ω order (sampler_fits hN hw) (dyadic N b) 0 (N^d)
    (by omega) ha (hv.trans_le hpow) (hb.trans_le hpow) hs (by rw [hzero]; exact hx)
  rw [hzero] at hrun
  obtain ⟨z,t,hr,ht,hout,_⟩ := hrun
  exact ⟨_,runsTo_of_entry rfl (by omega) hr rfl hout,by omega⟩

/-- Apply this to either the ordinary or the scaled second sampler.
It identifies the actual words used by the entry with the first
projection of every terminating mathematical trial read. -/
theorem read_first {F : Type*} [Fintype F] (Q : PrefixSampler F)
    (he : 2 ^ Nat.clog 2 R = R) {q : ℕ} {x : E → Fin R} {y : F}
    (hq : ((RangeSampler.indexed order h).pair Q).read ω = some (q,x,y)) :
    x = sample order h ω ∧ ∃ r, Q.read (skipBits (m*w) ω) = some (r,y) ∧ m*w+r = q := by
  obtain ⟨a,b,hu,hv,rfl⟩ := ((RangeSampler.indexed order h).sequence_iff Q).mp hq
  rw [(indexed_read order h ω he).1] at hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hu)
  exact ⟨rfl,b,hv,rfl⟩

end GraphicMI.Ram.Perturb.Sampled
