module

public import GraphicMI.Ram.ArborMask
public import GraphicMI.Ram.ColorWitness

/-! Finish a successful search by writing its adjacent-budget certificates. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep WordRAM.Std TrialSetup LGraph Fresh.Arbor Fresh.Driver ColorPublisher

variable {m n w f : ℕ} {G : LGraph (Fin n) (Fin m)} {p : Program} {σ : Bits}

theorem pure_call {W : ℕ} {vs : List ℕ} {ret t : ℕ} {P Q : Assn} {code : List Stmt}
    (hp : p.HasAt f code) (hd : ∀ s ∈ code, s.NoRand)
    (hm : Meets W (Padded.program f code) f
      ((Fresh.Driver.finish vs ret P Q).withCost fun _ _ => t)) (hq : Flat Q) :
    Call W p f vs σ 0 ((t:ENNReal)+1) P (·=ret) (fun _ => Q) := by
  intro st args hf ω r hw hv ho hs
  have ho' : Owned W hf ((Fresh.Driver.finish vs ret P Q).pre () vs) st := by
    change Owned W hf (⌜vs=vs⌝ * P) st
    rw [Assn.pure_of_holds (show vs=vs from rfl),one_mul]
    exact ho
  obtain ⟨z,k,v,hr,hz,hy,ht,heap,hpost,hf⟩ :=
    Owned.call_at r ω hp hd hm hw hv ho' (fun _ => Flat.mul (Flat.pure _) hq)
  obtain ⟨he,hq'⟩ := Assn.pure_mul_apply.mp hpost
  refine ⟨z,k,v,hr,(Nat.cast_le.mpr ht).trans ?_,hz,hy,he,_,hq',hf⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (argsSize args:ENNReal)]

wram_def publish (cp emitP : ℕ) (m,n,r,x,lo,hi,h,d,last) {
  mem[d] := 1
  mem[d+1] := r
  q := cp(hi,d+2,m)
  if m {
    q := emitP(m,n,x,lo,h,d+2+m)
  }
  return last
}

def emitCode (f : ℕ) := [publish (f+1) (f+2),copy] ++ ColorPath.code (f+2)

def emitTime (m : ℕ) := ColorPath.cost m + 40*m+170

def reserved (d m : ℕ) := Assn.free d (m+m+m+2)

noncomputable def answer (d : ℕ) (Z : Option (Boundary G)) :=
  (d ↦ Child.status Z) * Assn.list (d+1) (data Z)

theorem answer_none (d : ℕ) : answer d (none : Option (Boundary G)) = reserved d m := by
  rw [reserved,show m+m+m+2 = m+m+m+1+1 from rfl,Assn.free_succ]
  rfl

variable (B : Boundary G) (x lo hi h d last : ℕ)

def endpoints (G : LGraph (Fin n) (Fin m)) (x : ℕ) :=
  Assn.list x (srcCells (graph G)) * Assn.list (x+m) (dstCells (graph G))

noncomputable def ready :=
  endpoints G x * Assn.list lo (ColorPublisher.colors B.low.blocks) * Assn.list hi (ColorPublisher.colors B.high.blocks) *
    Assn.free h (29*m) * reserved d m

theorem ready_flat : Flat (ready B x lo hi h d) := by
  unfold ready endpoints reserved
  repeat' first | apply Flat.free | apply Flat.list | apply Flat.mul

theorem answer_some : answer d (some B) =
    (d ↦ 1) * (d+1 ↦ B.hi) * Assn.list (d+2) (ColorPublisher.colors B.high.blocks) *
      Assn.list (d+2+m) (mask B.low.blocks) := by
  rw [answer,data,output,Assn.list_cons,Assn.list_append,colors_length]
  simp only [mul_assoc]; rfl

theorem outlet (m d : ℕ) :
    reserved d m = (d ↦ 0) * (d+1 ↦ 0) * Assn.list (d+2) (List.replicate m 0) *
      Assn.free (d+2+m) (m+m) := by
  rw [reserved,Assn.free_succ,Assn.free_succ,show m+m+m=m+(m+m) by omega,Assn.free_add]
  simp only [mul_assoc]

theorem mask_empty (hm : m = 0) : Assn.free (d+2+m) (m+m) =
    Assn.list (d+2+m) (mask B.low.blocks) := by
  unfold Assn.free
  congr 1
  have he := mask_length B.low.blocks
  rw [List.eq_nil_of_length_eq_zero (he.trans (by omega))]
  simp [hm]

set_option maxHeartbeats 1900000 in
theorem publish_meets (hp : p.HasAt f (emitCode f)) (hb : B.Valid)
    (hx : x+m+m < 2^w) (hh : h+29*m < 2^w) (hd : d+(m+m+m+2) < 2^w)
    (hw : 8 < 2^w) (hk : 2*m*m+2*m+1 < 2^w) :
    Meets w p f ((Fresh.Driver.finish [m,vertices G,B.hi,x,lo,hi,h,d,last] last
      (ready B x lo hi h d) (answer d (some B))).withCost fun _ _ => emitTime m) := by
  have h0 : p.procs[f]? = some (publish (f+1) (f+2)) := hp.head
  have hc := copy_meets (p := p) (w := w) (f := f+1) (hp 1 (by simp [emitCode]))
  have hl := colors_length B.high.blocks
  have hz := List.length_replicate (a := (0:ℕ)) (n := m)
  unfold ready endpoints
  rw [answer_some]
  sep_enter
  sep_apply outlet m d
  iterate 2 sep_step
  sep_step from (ColorPublisher.colors B.high.blocks,List.replicate m 0)
  sep_step
  · have hm : 0 < m := by omega
    let C := compressed B.low.blocks
    let e := (ColorPath.finds C (hb.short hm)).choose
    have he : ColorPath.find C m = e.val := (ColorPath.finds C (hb.short hm)).choose_spec.1
    have hP : p.HasAt (f+2) (ColorPath.code (f+2)) := by unfold emitCode at hp; exact tail_at hp
    have hv := vertices_le G
    have hle := Nat.mul_le_mul (show vertices G ≤ 2*m by omega) ((Nat.sub_le _ 1).trans hb.bounded)
    have h1 := ColorPath.extract_meets C e hP hw (by omega) (by nlinarith) hv he
    sep_apply congrArg (Assn.list lo) (ArborTrial.colors B.low.blocks).symm
    sep_step from ()
    have hmask : mask B.low.blocks = ColorPath.bitmap (graph G) (ColorPath.witness C e) :=
      dite_eq_left (hb.short hm)
    sep_apply congrArg (Assn.list (d+2+m)) hmask.symm
    sep_run
    unfold emitTime; omega
  · sep_apply mask_empty B d (by omega)
    sep_run
    unfold emitTime; omega

set_option maxHeartbeats 1600000 in
theorem clean_emit (f : ℕ) : ∀ s ∈ emitCode f, s.NoRand := by
  intro s hs
  simp only [emitCode,ColorPath.code,ColorPath.arcCode,Renumber.code,Flood.code,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|((rfl|rfl|rfl)|((rfl|rfl|rfl|rfl|rfl)|((rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl)))) <;> wram_no_rand

theorem publish_call (hp : p.HasAt f (emitCode f)) (hb : B.Valid)
    (hx : x+m+m < 2^w) (hh : h+29*m < 2^w) (hd : d+(m+m+m+2) < 2^w)
    (hw : 8 < 2^w) (hk : 2*m*m+2*m+1 < 2^w) :
    Call w p f [m,vertices G,B.hi,x,lo,hi,h,d,last] σ 0 ((emitTime m:ENNReal)+1)
      (ready B x lo hi h d) (·=last) (fun _ => answer d (some B)) :=
  pure_call hp (clean_emit f)
    (publish_meets B x lo hi h d last (Padded.placed _ _) hb hx hh hd hw hk)
    (Flat.mul (Flat.cell _ _) (Flat.list _ _))

end GraphicMI.Ram.ArborTrial
