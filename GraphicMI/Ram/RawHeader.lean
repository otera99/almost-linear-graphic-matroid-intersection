module

public import GraphicMI.Ram.RawContext

/-! Read the computed dimensions, compact vertex counts and ranks. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup CentroidRoots Normalize
open Child (graph vertices)

variable {st : State} {R P Q : Assn} {hf : Heap} {W a y : ℕ}

/-- A view of memory, with no claim to exclusive ownership. -/
def View (P : Assn) (st : State) := ∃ h c, P h c ∧ Heap.In h st.mem

theorem view (h : Owned W hf P st) : View P st := by
  obtain ⟨g,hg,hd,hi,_⟩ := h
  exact ⟨g,0,hg,((Heap.in_union hd).mp hi).1⟩

theorem View.parts (h : View (P * Q) st) : View P st ∧ View Q st := by
  obtain ⟨_,_,⟨g,h,x,y,hd,rfl,_,hp,hq⟩,hi⟩ := h
  have hi' := (Heap.in_union hd).mp hi
  exact ⟨⟨g,x,hp,hi'.1⟩,⟨h,y,hq,hi'.2⟩⟩

theorem View.get (h : View (a ↦ y) st) : st.mem a = y := by
  obtain ⟨_,_,⟨rfl,_⟩,hi⟩ := h
  exact Heap.in_single.mp hi

theorem View.row {xs : List ℕ} (h : View (Assn.list a xs) st)
    (i : ℕ) (hi : i < xs.length) : st.mem (a+i) = xs[i] := by
  rw [Assn.list_eq_mid hi] at h
  exact h.parts.1.get

theorem discard (h : Owned W hf (P * Q) st) (hp : Flat P) : Owned W hf P st := by
  obtain ⟨_,⟨g,k,c,d,hgk,rfl,_,hg,_⟩,hd,hi,hk⟩ := h
  have he := Heap.disjoint_union_left.mp hd
  have hi' := (Heap.in_union hd).mp hi
  obtain rfl := hp hg
  exact ⟨g,hg,he.1,(Heap.in_union he.1).mpr
    ⟨((Heap.in_union hgk).mp hi'.1).1,hi'.2⟩,(Heap.addrOk_union.mp hk).1⟩

variable {m n r N b A : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {x : Addr}

structure Header (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (x : Addr) (N b A : ℕ) (st : State) : Prop where
  depth : st.mem (x.hdr m) = levels N
  classes : st.mem (x.hdr m+1) = classBudget N
  range : st.mem (x.hdr m+2) = perturbRange N b
  count : st.mem (x.hdr m+3) = trialRounds N b A
  left : st.mem (x.work m) = vertices G (live G H)
  right : st.mem (x.work m+1) = vertices H (live G H)
  rank : st.mem (Normalize.left (x.work m) m+2*m) =
    (selected (graph G (live G H)) (live G H).card).card
  rank' : st.mem (Normalize.right (x.work m) m+2*m) =
    (selected (graph H (live G H)) (live G H).card).card

theorem read_header (h : View (header G H x N b A) st) : Header G H x N b A st := by
  unfold header at h
  obtain ⟨h₃,e₄⟩ := h.parts
  obtain ⟨h₂,e₃⟩ := h₃.parts
  obtain ⟨h₁,e₂⟩ := h₂.parts
  obtain ⟨u,e₁⟩ := h₁.parts
  exact ⟨u.row 0 (by simp [TrialParams.output]),u.row 1 (by simp [TrialParams.output]),
    u.row 2 (by simp [TrialParams.output]),u.row 3 (by simp [TrialParams.output]),
    e₁.get,e₂.get,e₃.get,e₄.get⟩

end GraphicMI.Ram.Raw
