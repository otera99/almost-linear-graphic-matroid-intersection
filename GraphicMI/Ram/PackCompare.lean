module

public import GraphicMI.Ram.SingleRawMain
public import GraphicMI.Ram.PerturbRank

/-! # Theorem 3 comparison front end

The integer trial consumes signs and magnitudes of the negative score.
The comparison stage writes these two columns directly into the memory
where the trial expects them. It reuses the two scratch columns of the
ranking pass, so there is no scratch to reclaim before the first trial.
-/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM WordRAM.Sep WordRAM.Std Rank

wram_def prepare (rankP : ℕ) (len) {
  m := mem[0]
  weight := mem[5]
  z := rankP(m,len,len+m)
  for i in 0 .. m {
    x := mem[len+m+i]
    mem[len+i] := 1 - (x == 0)
    mem[len+m+i] := x + (x == 0)*weight
  }
  return len+m+m
}

variable {m n N b A k w : ℕ} (q : Queries) (G : LGraph (Fin n) (Fin m))
  (a : Fin m → ℤ) (weight : Bool)

def input (N b A k : ℕ) :=
  [m,N,b,A,k,weight.toNat] ++ srcCells G ++ dstCells G

def integer (N b A k : ℕ) :=
  input G weight N b A k ++ Perturb.signs (-a) ++ Perturb.mags (-a)

@[simp] theorem input_length (N b A k : ℕ) :
    (input G weight N b A k).length = 6+2*m := by simp [input]; omega

@[simp] theorem integer_length (N b A k : ℕ) :
    (integer G a weight N b A k).length = 6+4*m := by simp [integer]; omega

theorem decode_negative {x : ℕ} {z : ℤ}
    (h : (if weight then Rank.decode x else (x:ℤ)) = z) :
    let zbit := if x = 0 then 1 else 0
    1-zbit = Perturb.sign (-z) ∧ x+zbit*weight.toNat = (-z).natAbs := by
  subst z
  cases weight <;> by_cases hx : x = 0 <;> simp [Rank.decode,Perturb.sign,hx]

def time (m : ℕ) := msortCost 60 17 m + 190*m + 210

def spec (N b A k : ℕ) : OSpec Unit Unit where
  pre _ args _ := ⌜args = [(input G weight N b A k).length]⌝ * $ (time m : ℤ) *
    Assn.list 0 (input G weight N b A k ++ List.replicate (m+m) 0)
  post _ _ _ v _ := ⌜v = (integer G a weight N b A k).length⌝ *
    Assn.list 0 (integer G a weight N b A k)

def columns (N b A k : ℕ) :=
  Assn.list 0 [m,N,b,A,k,weight.toNat] * Assn.list 6 (srcCells G ++ dstCells G)

theorem before (N b A k : ℕ) :
    let len := (input G weight N b A k).length
    Assn.list 0 (input G weight N b A k ++ List.replicate (m+m) 0) =
      columns G weight N b A k * Assn.list len (List.replicate m 0) *
      Assn.list (len+m) (List.replicate m 0) := by
  dsimp only
  rw [Assn.list_append,zero_add,List.replicate_add,Assn.list_append,List.length_replicate,
    mul_assoc]
  simp only [input,List.append_assoc,columns,Assn.list_append,zero_add,List.length_append,
    show [m,N,b,A,k,weight.toNat].length = 6 by rfl,mul_assoc,Nat.add_assoc]

theorem after (N b A k : ℕ) :
    let len := (input G weight N b A k).length
    Assn.list 0 (integer G a weight N b A k) =
      columns G weight N b A k * Assn.list len (Perturb.signs (-a)) *
      Assn.list (len+m) (Perturb.mags (-a)) := by
  simp only [integer,input,List.append_assoc,columns,Assn.list_append,zero_add,List.length_append,
    show [m,N,b,A,k,weight.toNat].length = 6 by rfl,mul_assoc,Nat.add_assoc,Perturb.signs_length]

def linked (p : Program) : Prop :=
  p.HasAt 1 (Single.Raw.prog.procs.tail ++ [prepare 7])

set_option maxHeartbeats 2000000 in
theorem prepare_meets (hq : Total q) (he : Perturb.Encodes a (scores q m) weight)
    {p : Program} (hp : linked p) (hs : 6+4*m < 2^w)
    (ha : ∀ i, (a i).natAbs < 2^w) :
    OMeets (oracle q) w p 20 (spec G a weight N b A k) := by
  have hw : 2 < 2^w := by omega
  have hp₀ : p.procs[20]? = some (prepare 7) := hp 19 (by decide)
  have ho : (oracle q).call 20 = none := rfl
  have hr := Single.prepare_meets q m hq (p := p) hw
    (hp 6 (by decide)) (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)) (hp 3 (by decide))
  have hsc := he.1
  have hsg := Perturb.signs_length (-a)
  have hsz := Perturb.mags_length (-a)
  have hlen := input_length G weight N b A k
  have hout := integer_length G a weight N b A k
  sep_enter
  sep_apply before G weight N b A k
  unfold columns
  iterate 2 sep_step
  subst m_1 weight_1
  sep_step from ()
  sep_for (fun i (x : ℕ) =>
    ⟨[(input G weight N b A k).length,m,weight.toNat,0,i,x], ds, i ≤ m, 64*(m-i)+8,
      [Assn.list 0 [m,N,b,A,k,weight.toNat], Assn.list 6 (srcCells G ++ dstCells G),
       Assn.list (input G weight N b A k).length ((Perturb.signs (-a)).take i ++ (Rank.order q m).drop i),
       Assn.list ((input G weight N b A k).length+m)
        ((Perturb.mags (-a)).take i ++ (scores q m).drop i)]⟩) with x
  · have hx := he.2 ⟨i,hhi⟩
    simp only [List.getD_eq_getElem _ _ (show i < (scores q m).length by omega)] at hx
    obtain ⟨hsg',hsz'⟩ := decode_negative weight hx
    have hv := ha ⟨i,hhi⟩
    have hget := getElem_take_append_drop (P := Perturb.mags (-a)) (Y := scores q m) (i := i) (by omega) (by omega) (by simp; omega)
    have hv' := Rank.order_length q m
    sep_run
    all_goals try apply set_take_append_drop (by omega) (by omega)
    all_goals subst_vars
    all_goals simp only [hget]
    · cases weight <;> simp; split <;> omega
    · rw [hsz',Int.natAbs_neg]; exact hv
    · simpa only [Perturb.signs,List.getElem_ofFn, Pi.neg_apply] using hsg'.symm
    · simpa only [Perturb.mags,List.getElem_ofFn, Pi.neg_apply] using hsz'.symm
  · have hout' := after G a weight N b A k
    unfold columns at hout'
    sep_apply (congrArg (Assn.list (input G weight N b A k).length)
      (take_append_drop_eq hsg.le (Rank.order_length q m).le))
    sep_apply (congrArg (Assn.list ((input G weight N b A k).length+m))
      (take_append_drop_eq hsz.le hsc.le))
    sep_apply hout'.symm
    sep_run
  · unfold time; omega

end GraphicMI.Ram.PackCompare
