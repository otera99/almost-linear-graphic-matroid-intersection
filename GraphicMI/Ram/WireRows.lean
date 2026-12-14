module

public import GraphicMI.Ram.Wiring
public import GraphicMI.Ram.CoreArcs
public import GraphicMI.Ram.LinkArcs

/-! The four arrays needed to emit the nontrivial part of a gate network. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow GateOrder

def links (xs : List (Option ℕ)) (off : ℕ) (rev : Bool) (a b c : ℕ) :=
  List.ofFn (linkRow xs off rev a b c)

theorem links_ofFn {n : ℕ} (f : Fin n → Option ℕ) (off : ℕ) (rev : Bool) (a b c : ℕ) :
    links (List.ofFn f) off rev a b c =
      List.ofFn (fun i => GateOrder.link off rev (a+i.val) b c (f i)) := by
  apply List.ext_getElem
  · simp [links]
  · intro i hi hj
    simp [links,linkRow]

namespace Wiring
variable {m o g : ℕ} (W : Wiring m o g)

def starts (r : Bool) := List.ofFn fun i => W.entry i r
def exits := List.ofFn fun i => some (W.exit i)
def parents := List.ofFn W.up

@[simp] theorem starts_length (b : Bool) : (W.starts b).length = m := List.length_ofFn
@[simp] theorem exits_length : W.exits.length = g := List.length_ofFn
@[simp] theorem parents_length : W.parents.length = g := List.length_ofFn

def wireRows (off : ℕ) (rev : Bool) (M : ℕ) :=
  (links (W.starts false) off rev 1 (gateBase m o) M ++
   links (W.starts true) off rev 1 (gateBase m o) M) ++
  (links W.exits off rev (upperBase m o g) (outputBase m) M ++
   links W.parents off rev (upperBase m o g) (gateBase m o) M)

theorem parts (d M off : ℕ) (rev : Bool) :
    sections m o g d M off rev W.entry W.exit W.up =
      coreRows m o g d off rev ++ W.wireRows off rev M := by
  simp only [sections,wireRows,coreRows,starts,exits,parents,links_ofFn,GateOrder.link]

@[simp] theorem length_wire (off : ℕ) (rev : Bool) (M : ℕ) :
    (W.wireRows off rev M).length = (m+m)+(g+g) := by simp [wireRows,links,Nat.add_assoc]

theorem indexed {n : ℕ} {f : Fin n → Option ℕ} {k : ℕ}
    (h : ∀ i j, f i = some j → j < k) : ∀ x ∈ List.ofFn f, optIndex x ≤ k := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  cases he : f i with
  | none => exact Nat.zero_le _
  | some j => exact Nat.succ_le_of_lt (h _ _ he)

theorem ranges {off w : ℕ} (hw : off+1+m+o+g+g < 2^w) :
    (∀ x ∈ W.starts false, off+gateBase m o+optIndex x < 2^w) ∧
    (∀ x ∈ W.starts true, off+gateBase m o+optIndex x < 2^w) ∧
    (∀ x ∈ W.exits, off+outputBase m+optIndex x < 2^w) ∧
    (∀ x ∈ W.parents, off+gateBase m o+optIndex x < 2^w) := by
  have entry (r : Bool) : ∀ x ∈ W.starts r, off+gateBase m o+optIndex x < 2^w := by
    intro x hx
    have he := indexed (f := fun i => W.entry i r) (fun i => W.entry_lt i r) x hx
    unfold gateBase
    omega
  refine ⟨entry false,entry true,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have h := W.exit_lt i
    simp only [optIndex,outputBase]
    omega
  · intro x hx
    have h := indexed W.up_lt x hx
    unfold gateBase
    omega

theorem join (off : ℕ) (rev : Bool) (M a : ℕ) :
    Assn.list a (arcListWords (links (W.starts false) off rev 1 (gateBase m o) M)) *
    Assn.list (a+m*15) (arcListWords (links (W.starts true) off rev 1 (gateBase m o) M)) *
    Assn.list (a+(m+m)*15) (arcListWords (links W.exits off rev (upperBase m o g) (outputBase m) M)) *
    Assn.list (a+(m+m)*15+g*15) (arcListWords (links W.parents off rev (upperBase m o g) (gateBase m o) M)) =
    Assn.list a (arcListWords (W.wireRows off rev M)) := by
  simp only [wireRows,arcListWords_append,Assn.list_append,arcListWords_length,
    List.length_append,links,List.length_ofFn,starts_length,exits_length,mul_assoc,Nat.add_mul]

end Wiring
end GraphicMI.Ram
