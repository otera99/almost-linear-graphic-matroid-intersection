module

public import GraphicMI.Ram.Padded

/-! Framing a zero-credit call while retaining caller allocations. -/

@[expose] public section
namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep

variable {W : ℕ} {hf : Heap} {st : State} {P Q R : Assn}

theorem Flat.cell (a v : ℕ) : Flat (a ↦ v) := fun h => h.2

theorem Flat.free (a n : ℕ) : Flat (Assn.free a n) := Flat.list _ _

theorem Flat.sup {ι : Type*} (F : ι → Assn) (h : ∀ i, Flat (F i)) : Flat (⨆ i, F i) := by
  intro a c ha
  obtain ⟨i,hi⟩ := (Assn.iSup_apply F a c).mp ha
  exact h i hi

theorem Owned.mono (h : Owned W hf P st) (he : P ≤ Q) : Owned W hf Q st := by
  obtain ⟨a,ha,hs⟩ := h
  exact ⟨a,he _ _ ha,hs⟩

theorem Owned.split (ho : Owned W hf (P * R) st) (hp : Flat P) :
    ∃ h : Heap, Owned W (h.union hf) P st ∧
      ∀ {Q : Assn} {z : State}, Owned W (h.union hf) Q z → Owned W hf (Q * R) z := by
  obtain ⟨_,⟨a,b,ca,cb,hab,rfl,hc,ha,hb⟩,hd,hin,hok⟩ := ho
  obtain rfl := hp ha
  have hcb : cb = 0 := by omega
  subst cb
  have hdf := Heap.disjoint_union_left.mp hd
  have hr := Heap.addrOk_union.mp hok
  rw [Heap.union_assoc] at hin
  refine ⟨b,⟨a,ha,Heap.disjoint_union_right.mpr ⟨hab,hdf.1⟩,hin,hr.1⟩,?_⟩
  rintro Q z ⟨a',ha',hd',hin',hok'⟩
  have hf' := Heap.disjoint_union_right.mp hd'
  exact ⟨a'.union b,⟨_,_,_,_,hf'.1,rfl,rfl,ha',hb⟩,Heap.disjoint_union_left.mpr ⟨hf'.2,hdf.2⟩,
    by rwa [Heap.union_assoc],Heap.addrOk_union.mpr ⟨hok',hr.2⟩⟩

end GraphicMI.Ram.TrialSetup
