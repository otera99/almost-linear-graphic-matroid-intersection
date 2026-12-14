module

public import GraphicMI.Ram.PackOracle

/-! Execute the comparison stage on the input, then hand the exact
integer input memory and the untouched stream to the randomized stage. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare

open WordRAM WordRAM.Sep Rank

variable {m n N b A k W r T f : ℕ} (q : Queries) (G : LGraph (Fin n) (Fin m))
  (a : Fin m → ℤ) (weight : Bool) {P p : Program} {ω : Bits} {xs ys : List ℕ}

def start (xs : List ℕ) := startState [xs.length] (initMem xs) 0

def whole (xs ys : List ℕ) (r T : ℕ) : OSpec Unit Unit where
  pre _ args _ := ⌜args = [xs.length]⌝ * $ (T : ℤ) *
    Assn.list 0 (xs ++ List.replicate r 0)
  post _ _ _ v _ := ⌜v = ys.length⌝ * Assn.list 0 ys

theorem whole_runs (hp : p.HasAt 1 P.procs.tail) (hc : P.procs.all clean)
    (h : OMeets (oracle q) W P f (whole xs ys r T)) (ho : (oracle q).call f = none)
    (hy : 0 < ys.length) (hs : xs.length + r < 2^W) (hw : ∀ x ∈ xs, x < 2^W) :
    ∃ body z t, P.procs[f]? = some body ∧
      RunsO (oracle q) W p ω body (start xs) () (.returned ys.length) z () t ∧
      t ≤ T ∧ z.pos = 0 ∧ ListAt z.mem 0 ys ∧ ZeroFrom z.mem (xs.length+r) := by
  simp only [OMeets,ho] at h
  obtain ⟨body,hb,ht⟩ := h
  have hmem : ∀ i, initMem xs i < 2 ^ W := by
    intro i
    by_cases hi : i < xs.length
    · rw [initMem,List.getD_eq_getElem _ _ hi]
      exact hw _ (List.getElem_mem hi)
    · rw [zeroFrom_initMem xs i (by omega)]
      omega
  have hh : ListAt (initMem xs) 0 (xs ++ List.replicate r 0) :=
    listAt_append.mpr ⟨listAt_initMem xs,(zeroFrom_initMem xs).listAt_replicate (by omega)⟩
  obtain ⟨heap,hl,hin,hok⟩ := Assn.exists_list_of_listAt (w := W) hh (by simp; omega)
  have hpre : (⌜argRegs [xs.length] = argRegs [xs.length] ∧ True⌝ *
      (whole xs ys r T).pre () [xs.length] ()) heap T :=
    Assn.pure_mul_apply.mpr ⟨⟨rfl,trivial⟩,Assn.pure_credits_apply.mpr
      ⟨rfl,by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o,z,_,t,_,hr,⟨_,post⟩,hst,_,_,hsame,_,ht⟩ :=
    (ht () [xs.length] ()).runs (fun _ _ _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := start xs) hpre hin (fun i v hi => ⟨hok i v hi,rfl⟩)
      (wordsOk_startState (by simp; omega) hmem) ω
  obtain ⟨_,_,_,_,hd,rfl,_,hout,_⟩ := post
  obtain ⟨hv,hs'⟩ := Assn.pure_mul_apply.mp hout
  have hat := Assn.listAt_of_list hs' ((Heap.in_union hd).mp hst).1
  have hz : ZeroFrom z.mem (xs.length+r) := by
    intro i hi
    refine (hsame i ?_).trans (zeroFrom_initMem xs i (by omega))
    by_contra hx
    have hh' := (Assn.list_dom hl hx).2
    simp only [List.length_append,List.length_replicate,zero_add] at hh'
    omega
  obtain ⟨hr',hpos⟩ := transmit hp hc hr (List.all_eq_true.mp hc _ (List.mem_of_getElem? hb))
  change o.value = ys.length at hv
  cases o with
  | normal => change 0 = ys.length at hv; omega
  | returned v =>
    change v = ys.length at hv
    subst v
    exact ⟨body,z,t,hb,hr',by omega,hpos,hat,hz⟩

theorem same_mem {mem : ℕ → ℕ} (h : ListAt mem 0 ys) (hz : ZeroFrom mem ys.length) :
    mem = initMem ys := by
  funext i
  by_cases hi : i < ys.length
  · simpa using (h i hi).trans (listAt_initMem ys i hi).symm
  · exact (hz i (by omega)).trans (zeroFrom_initMem ys i (by omega)).symm

theorem prep_runs (hq : Total q) (he : Perturb.Encodes a (scores q m) weight)
    (hp : linked p) (hs : 6+4*m < 2^W)
    (ha : ∀ i, (a i).natAbs < 2^W)
    (hw : ∀ v ∈ input G weight N b A k, v < 2^W) :
    ∃ t, RunsO (oracle q) W p ω (.call 0 20 [.reg 0])
      (start (input G weight N b A k)) () .normal
      (start (integer G a weight N b A k)) () t ∧ t ≤ time m + 2 := by
  let xs := input G weight N b A k
  let ys := integer G a weight N b A k
  have hl : xs.length+(m+m) = ys.length := by simp [xs,ys]; omega
  have hm : OMeets (oracle q) W front 20 (whole xs ys (m+m) (time m)) :=
    prepare_meets q G a weight hq he front_linked hs ha
  have h := whole_runs (ω := ω) q (P := front) (p := p) hp front_clean hm rfl (by simp [ys])
    (by rw [hl,integer_length]; exact hs) hw
  rcases h with ⟨body,z,t,hb,hr,ht,hpos,hmem,hz⟩
  · rw [hl] at hz
    have hzy := same_mem hmem hz
    have hbody : p.procs[20]? = some body := by
      have hs' : p.procs[20]? = some (prepare 7) := hp 19 (by decide)
      have hh : some (prepare 7) = some body := hb
      exact hs'.trans hh
    refine ⟨1+t+1,(runsO_call_proc_iff (show (oracle q).call 20 = none from rfl)).mpr
      ⟨[xs.length],body,.returned ys.length,z,t,rfl,hbody,hr,rfl,?_,rfl⟩,by omega⟩
    change start ys = {z with regs := Function.update (start xs).regs 0 ys.length}
    have heq : (start ys).regs = Function.update (start xs).regs 0 ys.length := by
      funext i
      cases i <;> simp [start,startState]
    cases z
    simp only [start,startState] at heq hzy hpos ⊢
    rw [hzy,hpos,heq]


end GraphicMI.Ram.PackCompare
