module

public import GraphicMI.Ram.PairEntry

/-! The root receives its private arena strictly after the two
publication columns, the partition descriptors and the unit weights.
These fields are disjoint even when every input edge is a loop. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM WordRAM.Sep Fresh.Driver ScaledTrial ColorPublisher
open TrialSetup (Flat Owned)
open scoped ENNReal
set_option maxHeartbeats 1600000

variable {m n r N b A W k l base last : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {a : Fin m → ℤ} {st : State}
    {p : Program} {f : ℕ} {hf : Heap} {σ : Bits}

theorem layout_words (base : ℕ) :
    Assn.list 0 (inputWords G H a N b A k l) =
      header m N b A k l * Raw.input G H a (layout m k l base) := by
  rw [inputWords,Assn.list_append]
  congr 1
  unfold Raw.cells Raw.input Raw.original
  dsimp only [layout]
  simp only [Assn.list_append,List.length_append,show [m,N,b,A,k,l].length = 6 by rfl,src_length,dst_length,Perturb.signs_length]
  congr 5 <;> omega

def reserved (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A k l base W : ℕ) :=
  Raw.before G H a (layout m k l base) W * ((ans m base ↦ 0) * Assn.free (dst m base) (2*(k+l))) *
  (header m N b A k l * Assn.free base (m+m+1))

theorem alloc (ht : start m k l base < 2^W) :
    Assn.list 0 (inputWords G H a N b A k l) * tail W base =
    Assn.free (env m k l base) (5+m+m) * reserved G H a N b A k l base W := by
  have h := ht
  unfold start env dst ans at h
  rw [layout_words base,tail,
    show 2^W-base = (m+m+1)+(2*(k+l)+((5+m+m)+(2^W-start m k l base))+1) by
      unfold start env dst ans; omega,
    Assn.free_add' base (m+m+1),Assn.free_succ (base+(m+m+1)),Assn.free_add' (base+(m+m+1)+1),Assn.free_add' (base+(m+m+1)+1+2*(k+l))]
  dsimp only [reserved,Raw.before,layout,start,env,dst,ans]
  simp only [← Nat.add_assoc]
  ac_rfl

theorem handoff (C : Machine N b A) :
    C.P * reserved G H a N b A k l base C.w =
    PackingRoot.before C G H a (layout m k l base) k l (ans m base) (dst m base) *
      (header m N b A k l * Assn.free base (m+m+1)) := by
  dsimp only [reserved,PackingRoot.before]
  ac_rfl

theorem before_flat (C : Machine N b A) :
    Flat (PackingRoot.before C G H a (layout m k l base) k l (ans m base) (dst m base)) :=
  Flat.mul (Raw.before_flat _) (Flat.mul (Flat.mul C.flat (Flat.cell _ _)) (Flat.free _ _))

variable (Z : Option (G.DoublePacking H k l))

noncomputable def guardIn (base : ℕ) :=
  Machine.pairReceipt Fin.val (dst m base) Z * (ans m base ↦ Child.status Z) *
    Assn.free base (m+m+1)

def guardOut (base : ℕ) :=
  (ans m base ↦ Child.status Z) * (base ↦ Child.status Z) * Assn.list (base+1) (pairField Z)

theorem guard_input (C : Machine N b A) :
    PackingRoot.after C G H a (layout m k l base) (ans m base) (dst m base) Z last *
      (header m N b A k l * Assn.free base (m+m+1)) =
    guardIn Z base * (Assn.list 0 (inputWords G H a N b A k l) * C.P * tail C.w last) := by
  rw [layout_words base]
  dsimp only [PackingRoot.after,guardIn,result]
  ac_rfl

theorem guard_flat : Flat (guardIn Z base) := by
  refine Flat.mul (Flat.mul ?_ (Flat.cell _ _)) (Flat.free _ _)
  cases Z with
  | none => exact fun h => h
  | some B => exact Flat.mul (receipt_flat _ _ _) (receipt_flat _ _ _)

theorem post_flat (args : List ℕ) (y : ℕ) : Flat ((ColorPublisher.pairSpec Z W).post () args y) := by
  dsimp only [ColorPublisher.pairSpec]
  repeat' first | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
    (apply Flat.sup; intro)

theorem publish (hp : p.HasAt f (pairCode f)) (ht : start m k l base < 2^W) :
    Call W p f [m,k,l,dst m base,base,ans m base] σ 0 ((pairTime m k l:ℝ≥0∞)+1)
      (guardIn Z base) (· = 0) (fun _ => guardOut Z base) := by
  intro st args hf ω r hw he ho _
  have hu := ht
  unfold start env dst ans at hu
  have hpre : Owned W hf ((ColorPublisher.pairSpec Z W).pre () [m,k,l,dst m base,base,ans m base]) st := by
    refine ho.mono ?_
    intro g c h
    refine (Assn.iSup_apply _ _ _).mpr ⟨dst m base,(Assn.iSup_apply _ _ _).mpr
      ⟨base,(Assn.iSup_apply _ _ _).mpr ⟨ans m base,?_⟩⟩⟩
    rw [mul_assoc,mul_assoc]
    unfold guardIn at h
    rw [mul_assoc] at h
    exact Assn.pure_mul_apply.mpr ⟨⟨rfl,by unfold dst ans; omega,by omega⟩,h⟩
  obtain ⟨z,t,u,hr,hpos,hreg,hcost,post⟩ := Owned.call_at r ω hp (no_rand _)
    (pair_meets _ (by omega) (Padded.placed _ _)) hw he hpre (post_flat (W := W) Z _)
  obtain ⟨g,hpost,hg⟩ := post
  obtain ⟨d,h⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨b,h⟩ := (Assn.iSup_apply _ _ _).mp h
  obtain ⟨a,h⟩ := (Assn.iSup_apply _ _ _).mp h
  rw [mul_assoc,mul_assoc] at h
  obtain ⟨⟨heq,rfl⟩,hg'⟩ := Assn.pure_mul_apply.mp h
  cases heq
  refine ⟨z,t,0,hr,?_,hpos,hreg,rfl,g,?_,hg⟩
  · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
      (Nat.cast_le (α := ℝ≥0∞)).mpr hcost
  · unfold guardOut
    rwa [mul_assoc]

theorem next_free {P : Assn}
    (h : Owned W hf (guardOut Z base * (P * tail W last)) st)
    (hw : base < 2^W) : base < last := by
  by_contra! hle
  have hi : base-last < (List.replicate (2^W-last) (0:ℕ)).length := by simp; omega
  unfold guardOut tail Assn.free at h
  rw [Assn.list_eq_mid hi,Nat.add_sub_of_le hle] at h
  obtain ⟨_,⟨_,_,_,_,hd,_,_,⟨_,_,_,_,_,rfl,_,⟨_,_,_,_,_,rfl,_,_,⟨rfl,_⟩⟩,_⟩,
    ⟨_,_,_,_,_,rfl,_,_,⟨_,_,_,_,_,rfl,_,⟨rfl,_⟩,_⟩⟩⟩,_⟩ := h
  have hd' := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd).1).2
  have hd'' := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd').2).1
  simp [Heap.disjoint_single_left] at hd''

end GraphicMI.Ram.PairEntry
