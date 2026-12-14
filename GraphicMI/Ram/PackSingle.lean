module

public import GraphicMI.Ram.PackAdaptive
public import GraphicMI.Ram.SingleRaw
public import GraphicMI.Ram.RawEntry
import Mathlib.Tactic.Linarith

/-! Dispatch to the direct weighted forest algorithm on the same
comparison RAM. Its two output header cells precede the color column. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM WordRAM.Sep WordRAM.Std Rank MeasureTheory
open scoped ENNReal

variable {m n γ R : ℕ} {code : List Stmt} {q : Queries}

/-- Upper bound on real comparisons, independent of all restarts. -/
def queries (m : ℕ) := 10000*(m+1)*Ram.bits m

theorem single_runs (key : Fin (m+m) → ℕ) (H : LGraph (Fin n) (Fin m))
    (hq : Total q) (hc : Compact.compacted key = srcCells H ++ dstCells H)
    (hn : (Compact.names key).card = n) (hγ : 2 ≤ γ)
    (R : ℕ) (code : List Stmt) (ω : Bits) :
    let xs := Compact.input key
    ∃ t, Executed q (wordSize γ xs) (complete R code) xs ω (Single.result q H)
      t (queries m) ∧ t ≤ queries m := by
  let xs := Compact.input key
  let w := wordSize γ xs
  have hpw := pow_lt_two_pow_wordSize (show 1 ≤ γ by omega) xs
  have hl : n ≤ 2*m := by rw [two_mul,←hn]; exact Compact.card_le _
  have hm : xs.length + Single.Raw.extra n m < 2 ^ w := by
    have hx : m ≤ xs.foldr max 0 := by simp [xs,Compact.input]
    have he : xs.length = 2+(m+m) := Compact.input_length key
    have hm' : 3*m+4 ≤ xs.length + xs.foldr max 0 + 2 := by omega
    refine lt_of_le_of_lt ?_ (((Nat.pow_le_pow_left hm' 2).trans
      (Nat.pow_le_pow_right (by omega) hγ)).trans_lt hpw)
    unfold Single.Raw.extra Compact.extra Single.extra
    nlinarith
  have hw : ∀ x ∈ xs, x < 2^w := fun _ h =>
    lt_two_pow_wordSize_of_mem (show 1 ≤ γ by omega) h
  have hp : (complete R code).HasAt 1 Single.Raw.prog.procs.tail :=
    head_at (m := [prepare 7]) (prog_link _ _)
  have hh : OMeets (oracle q) w Single.Raw.prog 0
      (whole xs (Single.result q H) (Single.Raw.extra n m) (Single.Raw.cost n m)) :=
    Single.Raw.main_meets q key H hq hc hn hm
  obtain ⟨b,z,t,hb,hr,ht,_,hout,_⟩ := whole_runs (ω := ω) q hp single_clean hh rfl
    (by simp [Single.result]) hm hw
  change some single = some b at hb
  cases Option.some.inj hb
  have hmem : (start xs).mem 0 = 0 := by simp [start,xs,Compact.input,initMem,startState]
  have hr' : RunsO (oracle q) w (complete R code) ω
      (dispatch (Repeat.entry R 22 PackTrial.call PackTrial.len)) (start xs) ()
      (.returned (Single.result q H).length) z () (t+3) := by
    refine runsO_cond_iff.mpr ⟨0,t,?_,?_,?_⟩
    · rw [show (oracle q).isPriv = fun _ => false by rfl,Expr.evalOut_false]
      simp [Expr.eval,hmem]
    · simpa using hr
    · change t+3 = 2+t+1; omega
  have he := entry_runs (p := complete R code) rfl rfl
    (show xs.length < 2^w by omega) rfl hr' hout
  obtain ⟨L,hlog,hL⟩ := log_runsTo he
  have hbound : t+3+2 ≤ queries m := by
    have hc := Single.Raw.cost_le hl
    unfold queries Ram.bits
    nlinarith [Nat.zero_le (Nat.log 2 (m+2))]
  exact ⟨_,⟨he,L,hlog,hL.trans hbound⟩,hbound⟩

variable (G : LGraph (Fin n) (Fin m))

def keys := Compact.values G (Equiv.refl _).toEmbedding Fin.val

theorem arrays : Compact.input (keys G) = [0,m] ++ srcCells G ++ dstCells G := by
  rw [keys,Compact.input,Compact.input_arrays,List.append_assoc]
  rfl

def answer {k : ℕ} (Z : G.Packed k) : List ℕ :=
  if k = 1 then [(Compact.names (keys G)).card,m] ++ PackTrial.output Z
  else PackTrial.output Z

def correct {k : ℕ} (valid : G.Packed k → Prop) (ys : List ℕ) :=
  ∃ Z, valid Z ∧ answer G Z = ys

theorem output_single (Z : G.Packed 1) :
    PackTrial.output Z = Restrict.bitmap Z.labels := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < m := by simpa using hi
  let e : Fin m := ⟨i,hi'⟩
  simp only [PackTrial.output,Restrict.bitmap,List.getElem_ofFn]
  by_cases he : e ∈ Z.labels
  · obtain ⟨j,hj⟩ := (Z.blocks.covers _).mp he
    rw [ite_eq_left he]
    exact ((ColorPublisher.selected Z.blocks j e).mpr hj).trans (by omega)
  · rw [ite_eq_right he]
    exact (ColorPublisher.unused Z.blocks e).mpr he

theorem direct (hq : Total q) (a : Fin m → ℤ)
    (ha : ∀ i : Fin m, rank q m i = (a i).toNat) (hγ : 2 ≤ γ) (R : ℕ)
    (code : List Stmt) (ε : ℝ≥0∞) :
    let xs := Compact.input (keys G)
    Guarantee q (wordSize γ xs) (complete R code) xs
      (correct G (LGraph.Packed.Optimal (k := 1) a)) (queries m) (queries m) ε := by
  let f : Fin m ≃ Fin m := Equiv.refl _
  have hf : Compact.Faithful G f.toEmbedding Fin.val := fun _ _ h => Fin.ext h
  obtain ⟨v,hv⟩ := Compact.presents G f.toEmbedding Fin.val hf
  obtain ⟨hs,ho⟩ := Single.optimal q _ (f := f) hv hq a ha
  let Z : G.Packed 1 := ⟨_,LGraph.Blocks.leaf hs⟩
  have hz : Z.Optimal a := fun T hT => ho T (LGraph.packing_one_iff.mp hT)
  have he : answer G Z = Single.result q (Compact.graph G f.toEmbedding Fin.val) := by
    rw [answer,ite_eq_left rfl,output_single,Single.result]
    have hlabels : Z.labels = Single.chosen q (Compact.graph G f.toEmbedding Fin.val) := by
      change Finset.map f.toEmbedding _ = _
      ext i
      simp [f]
    rw [hlabels]
    rfl
  refine guarantee (B := fun _ => (queries m:ℝ≥0∞)) ?_ (by simp) (by simp)
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨t,ht,hbound⟩ := single_runs (keys G) _ hq
      (Compact.compacted_graph G f.toEmbedding Fin.val) rfl hγ R code ω
    exact ⟨_,t,ht,⟨Z,hz,he⟩,Nat.cast_le.mpr hbound⟩

end GraphicMI.Ram.PackCompare
