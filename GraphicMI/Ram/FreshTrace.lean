module

public import GraphicMI.Ram.FreshSetup

/-! Exact sampling charges of sequential calls, also after a random stopping time. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive Sampling

variable {ι α β γ : Type*} {T : ι → Type*}
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] {P : Source T}
    (C : ι → Cost) {i : ι} {a b : ℕ} {x : α} {y : β} {ω : Bits}

theorem offset_add (a b : ℕ) (ω : Bits) : skipBits b (skipBits a ω) = skipBits (a+b) ω :=
  funext fun _ => congrArg ω (Nat.add_assoc _ _ _).symm

theorem sample_ask {f : T i → Tree T β} {x : T i}
    (ha : (P i).read ω = some (a,x)) :
    sampling P C (.ask i f) ω = C i ω + sampling P C (f x) (skipBits a ω) := by
  simp only [sampling,PrefixSampler.value,PrefixSampler.rest,(P i).packet_read ha]

theorem sample_bind {t : Tree T α} {f : α → Tree T β} (h : read P t ω = some (a,x)) :
    sampling P C (t.bind f) ω =
      sampling P C t ω + sampling P C (f x) (skipBits a ω) := by
  induction t generalizing a ω with
  | ret y =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [sampling,Tree.bind,show skipBits 0 ω = ω from funext fun j => by simp [skipBits]]
  | ask i next ih =>
    obtain ⟨c,y,d,hc,hd,rfl⟩ := (ask_iff P).mp h
    rw [Tree.bind,sample_ask C hc,sample_ask C hc,ih y hd,offset_add,add_assoc]

theorem sample_fork {L : Tree T α} {R : Tree T β} {join : α → β → γ}
    (hL : read P L ω = some (a,x)) (hR : read P R (skipBits a ω) = some (b,y)) :
    sampling P C (fork L R join) ω =
      sampling P C L ω + sampling P C R (skipBits a ω) := by
  rw [fork,sample_bind C hL,sample_bind C hR]
  simp only [sampling,add_zero]

end GraphicMI.Ram.Fresh
