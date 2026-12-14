module

public import GraphicMI.Ram.Forest

/-!
# Exporting the component table of the greedy forest

Retain the union-find state after `scan`. One additional lookup per
compact vertex returns the representative of its whole component.
The output begins with the exact `Forest` output and appends n words.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open WordRAM WordRAM.Sep WordRAM.Std

wram_def dump (findP : ℕ) (a,n,out) {
  for i in 0 .. n {
    r := findP(a,i)
    mem[out + i] := r
  }
  return n
}

def column (n : ℕ) (S : ℕ → ℕ) := List.ofFn fun i : Fin n => S i

@[simp] theorem column_length (n : ℕ) (S : ℕ → ℕ) : (column n S).length = n := List.length_ofFn

def dumpSpec : Spec (ℕ × (ℕ → ℕ) × List ℕ) where
  pre := fun (n,S,xs) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a,n,out] ∧ xs.length = n⌝ * Assn.uf a n S * Assn.list out xs
  post := fun (n,S,_) args v => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a,n,out] ∧ v = n⌝ * Assn.uf a n S * Assn.list out (column n S)

def dumpCost (n : ℕ) := n * (ufFindCost n + 52) + 20

set_option maxHeartbeats 800000 in
theorem dump_meets {w : ℕ} {p : Program} {f findP : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (dump findP)) (hf : p.procs[findP]? = some ufFind) :
    Meets w p f (dumpSpec.withCost fun x _ => dumpCost x.1) := by
  have hfind := ufFind_meets (w := w) hf
  sep_enter ⟨n,S,xs⟩
  have ho := column_length n S
  sep_for (fun i (r : ℕ) =>
    ⟨[a,n,out,i,r],i ≤ n,(n-i) * (ufFindCost n + 30) + 5,
      [Assn.uf a n S,Assn.list out ((column n S).take i ++ xs.drop i)]⟩) with r
  · sep_step from (n,S)
    sep_run
    exact set_take_append_drop (by omega) (by omega) (by simp [column])
  · sep_run
    exact take_append_drop_eq ho.le h.le
  · simp only [dumpCost,Nat.sub_zero]
    push_cast
    wr_nlinarith

wram_def main (scanP dumpP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  k := scanP(len+m+n,n,m,2,2+m,len)
  z := dumpP(len+m+n,n,len+m)
  mem[0] := k
  return len + m + n
}

def prog : Program := ⟨[main 1 5,scan 2 3 4,ufInit,ufFind,ufUnion 3,dump 3]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m))

structure Valid (S : ℕ → ℕ) : Prop where
  same : Components G m S
  lt : ∀ x < n, S x < n
  idem : ∀ x < n, S (S x) = S x

noncomputable def emitted : Assn :=
  ⨆ S : ℕ → ℕ, ⌜Valid G S⌝ * Assn.list 0 (output G ++ column n S)

theorem emit {S : ℕ → ℕ} (h : Valid G S) :
    Assn.list 0 (output G ++ column n S) ≤ emitted G * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of S le_rfl)
  rw [Assn.pure_of_holds h,one_mul]

def extra (n m : ℕ) := m + n + 2*n
def cost (n m : ℕ) := scanCost n m + dumpCost n + 80

noncomputable def mainSpec : Spec Unit where
  pre _ args := ⌜args = [(encode G).length]⌝ * $ (cost n m : ℤ) *
    Assn.list 0 (encode G ++ List.replicate (extra n m) 0)
  post _ _ v := ⌜v = (output G).length + n⌝ * emitted G

theorem input_heap :
    let len := (encode G).length
    Assn.list 0 (encode G ++ List.replicate (extra n m) 0) =
      Assn.list 0 [n,m] * Assn.list 2 (srcCells G) * Assn.list (2+m) (dstCells G) *
      Assn.list len (List.replicate m 0) * Assn.list (len+m) (List.replicate n 0) *
      Assn.list (len+m+n) (List.replicate (2*n) 0) := by
  dsimp only [extra]
  rw [Assn.list_append, zero_add, List.replicate_add, Assn.list_append, List.length_replicate,
    List.replicate_add, Assn.list_append,List.length_replicate]
  unfold encode
  simp only [Assn.list_append,List.length_append,src_length,List.length_cons,List.length_nil,
    zero_add,mul_assoc]
  rw [Nat.add_assoc _ m n]

theorem split_output (S : ℕ → ℕ) :
    Assn.list 0 (output G ++ column n S) =
      Assn.list 0 (output G) * Assn.list ((encode G).length+m) (column n S) := by
  rw [Assn.list_append,zero_add,output_length]

set_option maxHeartbeats 1200000 in
theorem main_meets {w : ℕ} (hs : (encode G).length + extra n m < 2^w) :
    Meets w prog 0 (mainSpec G) := by
  have hp : prog.procs[0]? = some (main 1 5) := rfl
  have hlen := encode_length G
  have hout := output_length G
  have hscan := scan_meets G (p := prog) (f := 1) (initP := 2) (findP := 3) (unionP := 4)
    (w := w) (by omega) rfl rfl rfl rfl
  have hdump := dump_meets (p := prog) (f := 5) (findP := 3) (w := w) (by omega) rfl rfl
  unfold extra at hs
  sep_enter
  sep_apply input_heap G
  iterate 2 sep_step
  subst m_1 n_1
  sep_step
  subst k
  sep_apply state_eq G m ((encode G).length+m+n)
  sep_apply Assn.uf_eq ((encode G).length+m+n) n S
  have hu : UFInv n t S d := by assumption
  have hv : Valid G S := ⟨by assumption,hu.rep_lt,hu.rep_rep⟩
  sep_apply Assn.uf_intro hu
  sep_step from (n,S,_)
  sep_step
  sep_apply (output_heap G).symm
  sep_apply (split_output G S).symm
  sep_apply emit G hv
  sep_run
  unfold cost
  omega

theorem fits {c : ℕ} (hc : 2 ≤ c) :
    (encode G).length + extra n m < 2 ^ wordSize c (encode G) := by
  have hn : n ≤ (encode G).foldr max 0 := by simp [encode]
  have hlen := encode_length G
  refine lt_of_le_of_lt ?_ (pow_lt_two_pow_wordSize (by omega) _)
  apply le_trans _ (Nat.pow_le_pow_right (by omega) hc)
  unfold extra
  nlinarith

theorem runs {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ S t, Valid G S ∧
      RunsTo (wordSize c (encode G)) prog (encode G) ω (output G ++ column n S) t ∧
      t ≤ cost n m + 2 := by
  let input := encode G
  let w := wordSize c input
  let T := cost n m
  have hs := fits G hc
  have hp := main_meets G hs
  have hm : ∀ a, initMem input a < 2 ^ w := by
    intro a
    by_cases ha : a < input.length
    · simpa [initMem,List.getElem?_eq_getElem ha] using
        (lt_two_pow_wordSize_of_mem (show 1 ≤ c by omega) (List.getElem_mem ha))
    · rw [zeroFrom_initMem input a (by omega)]
      exact Nat.two_pow_pos _
  have hh : ListAt (initMem input) 0 (input ++ List.replicate (extra n m) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  have hlt : input.length + extra n m < 2^w := hs
  obtain ⟨heap,hlist,hin,hok⟩ := Assn.exists_list_of_listAt (w := w) hh (by simp; omega)
  have pre : (mainSpec G).pre () [input.length] heap T :=
    Assn.pure_credits_apply.mpr ⟨rfl,by rw [show (T : ℤ)-cost n m = 0 from sub_self _];exact hlist⟩
  have he : Assn.NoDebt (emitted G) :=
    Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)
  have contract := hp.meetsContract
    (fun _ _ _ => (Assn.noDebt_pure _).mul he) () heap T
  obtain ⟨body,hbody,o,st,time,hrun,⟨⟨_,_,post,hst⟩,_⟩,hcost⟩ :=
    contract [input.length] (initMem input) 0 ω (by simp; unfold input; omega) ⟨pre,hin,hok,hm⟩
  obtain ⟨_,_,_,_,hd,rfl,_,hpost,_⟩ := post
  obtain ⟨hv,hemit⟩ := Assn.pure_mul_apply.mp hpost
  obtain ⟨S,hh⟩ := (Assn.iSup_apply _ _ _).mp hemit
  obtain ⟨hS,hout⟩ := Assn.pure_mul_apply.mp hh
  have cells : ListAt st.mem 0 (output G ++ column n S) :=
    Assn.listAt_of_list hout ((Heap.in_union hd).mp hst).1
  have hret : o = .returned (output G ++ column n S).length := by
    change o.value = (output G).length + n at hv
    cases o <;> simp [Outcome.value] at hv ⊢ <;> omega
  subst o
  change time ≤ (T : ℤ).toNat at hcost
  refine ⟨S,time+2,hS,runsTo_of_entry hbody (by omega) hrun rfl cells,?_⟩
  unfold T at hcost
  omega

end GraphicMI.Ram.CentroidRoots
