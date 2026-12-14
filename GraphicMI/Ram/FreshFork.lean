module

public import GraphicMI.Ram.FreshRequest

/-! # Sequential children, with a fresh tape for every request -/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive

variable {ι α β γ : Type*} {T : ι → Type*} {w : ι → ℕ} {M r s : ℕ}
  {L : Tree T α} {R : Tree T β} {join : α → β → γ}

def fork (L : Tree T α) (R : Tree T β) (join : α → β → γ) : Tree T γ :=
  L.bind fun x => R.bind fun y => .ret (join x y)

theorem All.yes (t : Tree T α) : All (fun _ => True) t := by
  induction t with
  | ret x => exact trivial
  | ask i f ih => exact ih

theorem All.fork {B : γ → Prop} (h : ∀ x y, B (join x y)) :
    All B (Fresh.fork L R join) := by
  unfold Fresh.fork
  apply (All.yes L).bind
  intro x _
  apply (All.yes R).bind
  intro y _
  exact h x y

theorem Bound.fork (hL : Bound w L r) (hR : Bound w R s) :
    Bound w (Fresh.fork L R join) (r+s) := by
  apply hL.bind
  intro x
  exact hR.bind (m := 0) fun y => .ret _ _

variable [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] {P : Source T}

theorem Bad.fork {B : α → Prop} {C : β → Prop} {D : γ → Prop}
    (hL : Bad P M r L B) (hR : Bad P M s R C)
    (h : ∀ x y, ¬ B x → ¬ C y → ¬ D (join x y)) :
    Bad P M (r+s) (Fresh.fork L R join) D :=
  hL.bind fun x hx => hR.bind (s := 0) fun y hy => never P (h x y hx hy)

omit [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] in
theorem fork_iff {ω : Bits} {q : ℕ} {z : γ} :
    read P (fork L R join) ω = some (q,z) ↔
      ∃ a x b y, read P L ω = some (a,x) ∧ read P R (skipBits a ω) = some (b,y) ∧
        q = a+b ∧ z = join x y := by
  constructor
  · intro h
    obtain ⟨a,x,c,hx,hc,rfl⟩ := (bind_iff P).mp h
    obtain ⟨b,y,d,hy,hd,rfl⟩ := (bind_iff P).mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    exact ⟨a,x,b,y,hx,hy,rfl,rfl⟩
  · rintro ⟨a,x,b,y,hx,hy,rfl,rfl⟩
    exact (bind_iff P).mpr ⟨_,_,_,hx,(bind_iff P).mpr ⟨_,_,0,hy,rfl,rfl⟩,rfl⟩

end GraphicMI.Ram.Fresh
