module

public import GraphicMI.Ram.PackLayout
public import GraphicMI.Ram.ColorGuard
public import GraphicMI.Ram.RawRepeatHeap
public import GraphicMI.Ram.PackDispatch
public import GraphicMI.Ram.RepeatBudget

/-! Convert one packing receipt into the fixed status word and color
column consumed by the restart loop. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup Fresh.Driver ColorPublisher

variable {m n k W N b A base ans dst f : ℕ} {G : LGraph (Fin n) (Fin m)}
    {p : Program} {hf : Heap} {st : State} {args : List Expr}

def chosen (Z : Option (G.Packed k)) := Z.elim ∅ LGraph.Packed.labels

def assign : (Z : Option (G.Packed k)) → Option (G.Blocks k (chosen Z))
  | none => none
  | some B => some B.blocks

def output (Z : G.Packed k) := colors Z.blocks

@[simp] theorem output_length (Z : G.Packed k) : (output Z).length = m := colors_length _

theorem as_record (Z : Option (G.Packed k)) (dst : ℕ) :
    Machine.packReceipt Fin.val dst Z = receipt Fin.val dst (assign Z) := by
  cases Z <;> rfl

theorem as_status (Z : Option (G.Packed k)) : Child.status Z = Child.status (assign Z) := by
  cases Z <;> rfl

theorem guard_clean (f : ℕ) : ∀ s ∈ guardCode f, s.NoRand := by
  intro s h
  simp only [guardCode,ColorPublisher.code,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> wram_no_rand

theorem guard_flat (Z : Option (G.Packed k)) (args : List ℕ) (y : ℕ) :
    Flat ((guardSpec (assign Z) W).post () args y) := by
  unfold guardSpec
  dsimp only
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
    (apply Flat.sup; intro)

theorem publish_run (ω : Bits) (Z : Option (G.Packed k))
    (hp : p.HasAt f (guardCode f)) (hw : 2 < 2^W) (hb : base+1 < 2^W)
    (hd : dst+2*k < 2^W) (hs : WordsOk W st)
    (he : evalArgs W st args = some [k,dst,base,ans])
    (ho : Owned W hf (Machine.packReceipt Fin.val dst Z * (ans ↦ Child.status Z) *
      Assn.free base (m+1)) st) (r : ℕ) :
    ∃ z t, Runs W p ω (.call r f args) st .normal z t ∧ z.pos = st.pos ∧
      z.regs = Function.update st.regs r 0 ∧ t ≤ argsSize args + (100*(m+k)+160)+1 ∧
      Owned W hf ((ans ↦ Child.status Z) * (base ↦ Child.status Z) *
        Assn.list (base+1) (field (assign Z))) z := by
  rw [as_record,as_status] at ho
  have hpre : Owned W hf ((guardSpec (assign Z) W).pre () [k,dst,base,ans]) st := by
    refine ho.mono ?_
    intro g c h
    refine (Assn.iSup_apply _ _ _).mpr ⟨dst,(Assn.iSup_apply _ _ _).mpr
      ⟨base,(Assn.iSup_apply _ _ _).mpr ⟨ans,?_⟩⟩⟩
    rw [mul_assoc,mul_assoc]
    rw [mul_assoc] at h
    exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hd,hb⟩,h⟩
  obtain ⟨z,t,u,hr,hpos,hreg,ht,post⟩ := Owned.call_at r ω hp (guard_clean _)
    (guard_meets _ hw (Padded.placed _ _)) hs he hpre (guard_flat (W := W) Z _)
  obtain ⟨g,hpost,hg⟩ := post
  obtain ⟨d,h⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨b,h⟩ := (Assn.iSup_apply _ _ _).mp h
  obtain ⟨a,h⟩ := (Assn.iSup_apply _ _ _).mp h
  rw [mul_assoc,mul_assoc] at h
  obtain ⟨⟨heq,rfl⟩,hg'⟩ := Assn.pure_mul_apply.mp h
  cases heq
  rw [as_status,mul_assoc]
  exact ⟨z,t,hr,hpos,hreg,ht,g,hg',hg⟩

end GraphicMI.Ram.PackTrial
