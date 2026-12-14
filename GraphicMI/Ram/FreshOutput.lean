module

public import GraphicMI.Ram.FreshDriver
public import Mathlib.Data.List.OfFn

/-!
# Certificates returned by the recursive driver

There is a two-word descriptor (length, pointer) for every color,
including empty colors. Arrays contain the original labels, each once,
in the order induced by the input. On rejection they need not be read.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep LGraph TrialSetup

variable {V E : Type*} {G : LGraph V E} {N m k l r : ℕ} {S U W : Finset E}
    (name : E → ℕ)

def junk : Assn := fun _ c => c = 0

theorem discard {P : Assn} (h : Flat P) : P ≤ junk := fun _ _ hp => h hp

noncomputable def record (dst : ℕ) (S : Finset E) :=
  ⨆ (x : ℕ) (m : ℕ) (f : Fin m ↪ E), ⌜Finset.univ.map f = S⌝ *
    ((dst ↦ m) * (dst+1 ↦ x) * Assn.list x (Child.data (name ∘ f)))

noncomputable def records : ℕ → List (Finset E) → Assn
  | _, [] => 1
  | dst, S :: L => record name dst S * records (dst+2) L

noncomputable def receipt (dst : ℕ) : Option (G.Blocks k S) → Assn
  | none => junk
  | some B => records name dst (List.ofFn B.assign)

theorem records_flat (dst : ℕ) (L : List (Finset E)) : Flat (records name dst L) := by
  induction L generalizing dst with
  | nil => exact fun h => (Assn.one_apply.mp h).2
  | cons S L ih =>
    rw [records]
    refine Flat.mul ?_ (ih _)
    unfold record
    exact Flat.sup _ fun x => Flat.sup _ fun m => Flat.sup _ fun f =>
      Flat.mul (Flat.pure _) (Flat.mul (Flat.mul (Flat.cell _ _) (Flat.cell _ _)) (Flat.list _ _))

theorem receipt_flat (dst : ℕ) (z : Option (G.Blocks k S)) : Flat (receipt name dst z) := by
  cases z
  · exact fun h => h
  · exact records_flat _ _ _

theorem records_append (dst : ℕ) (L R : List (Finset E)) :
    records name dst (L ++ R) =
      records name dst L * records name (dst+2*L.length) R := by
  induction L generalizing dst with
  | nil => simp [records]
  | cons S L ih =>
    rw [List.cons_append,records,records.eq_def name dst (S :: L),ih,mul_assoc,List.length_cons]
    rw [show dst+2+2*L.length = dst+2*(L.length+1) by omega]

variable [DecidableEq E]

theorem assign_append (L : G.Blocks k S) (R : G.Blocks l U)
    (hd : Disjoint S U) (h : k+l = r) (he : S ∪ U = W) :
    List.ofFn (L.append R hd h he).assign = List.ofFn L.assign ++ List.ofFn R.assign := by
  subst r W
  change List.ofFn (Sum.elim L.assign R.assign ∘ finSumFinEquiv.symm) = _
  rw [List.ofFn_add]
  simp
  funext i
  change Sum.elim L.assign R.assign (finSumFinEquiv.symm (Fin.castAdd l i)) = L.assign i
  simp

theorem combine (dst : ℕ) (L : G.Blocks k S) (R : G.Blocks l U)
    (hd : Disjoint S U) (h : k+l = r) (he : S ∪ U = W) :
    receipt name dst (some L) * receipt name (dst+2*k) (some R) =
      receipt name dst (some (L.append R hd h he)) := by
  rw [receipt,receipt,receipt,assign_append,records_append,List.length_ofFn]

variable {a : E → ℤ} (Z : G.SplitAnswer S k a)
    (L : Option (G.Blocks (k/2) Z.left)) (R : Option (G.Blocks (k-k/2) Z.right))

theorem assemble (dst : ℕ) :
    receipt name dst L * receipt name (dst+2*(k/2)) R ≤
      receipt name dst (SplitOracle.assemble Z L R) := by
  have hf : receipt name dst L * receipt name (dst+2*(k/2)) R ≤ junk := discard (Flat.mul (receipt_flat name dst L) (receipt_flat name (dst+2*(k/2)) R))
  unfold SplitOracle.assemble
  split
  next h =>
    have hcast (B : G.Blocks k (Z.left ∪ Z.right)) :
        receipt name dst (some (h ▸ B : G.Blocks k S)) = receipt name dst (some B) := by
      generalize Z.left ∪ Z.right = W at h B
      subst W
      rfl
    cases L with
    | none => exact hf
    | some l =>
      cases R with
      | none => exact hf
      | some r =>
        simp only [SplitAnswer.join,Option.bind_some,Option.map_some,hcast]
        exact le_of_eq (combine _ _ _ _ _ _ _)
  next h => exact hf

omit [DecidableEq E] in
theorem single (D : Local G N) (x dst : ℕ) :
    (dst ↦ D.m) * (dst+1 ↦ x) * Assn.list x (Child.data (name ∘ D.ix)) ≤
      receipt name dst (SplitOracle.atLeaf G 1 D.edges) := by
  have hf : Flat ((dst ↦ D.m) * (dst+1 ↦ x) * Assn.list x (Child.data (name ∘ D.ix))) :=
    Flat.mul (Flat.mul (Flat.cell dst D.m) (Flat.cell (dst+1) x))
    (Flat.list x (Child.data (name ∘ D.ix)))
  unfold SplitOracle.atLeaf
  split
  next h =>
    change _ ≤ records name dst (List.ofFn (fun _ : Fin 1 => D.edges))
    simp only [List.ofFn_succ,List.ofFn_zero,records,mul_one]
    refine Assn.le_iSup_of x (Assn.le_iSup_of D.m (Assn.le_iSup_of D.ix ?_))
    rw [Assn.pure_of_holds D.image,one_mul]
  next h => exact discard hf

end GraphicMI.Ram.Fresh.Driver
