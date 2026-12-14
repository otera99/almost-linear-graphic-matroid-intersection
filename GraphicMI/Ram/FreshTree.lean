module

public import GraphicMI.SamplingTrial
public import GraphicMI.Risk

/-!
# Sampling anew at every node of an adaptive computation

A request index describes an alphabet and array lengths. Two calls with
identical descriptions never consult one another's answer. The tree may
carry arbitrary context from earlier calls. Each branch consumes exactly
the prefix ending at its own last accepted word.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM Sampling MeasureTheory Restart
open scoped ENNReal

variable {ι β γ : Type*} {T : ι → Type*}

def All (good : β → Prop) : Tree T β → Prop
  | .ret y => good y
  | .ask _ next => ∀ x, All good (next x)

theorem All.bind {t : Tree T β} {B : β → Prop} {C : γ → Prop} {f : β → Tree T γ}
    (h : All B t) (hf : ∀ x, B x → All C (f x)) : All C (t.bind f) := by
  induction t with
  | ret x => exact hf x h
  | ask _ _ ih => exact fun x => ih x (h x)

variable [∀ i, Fintype (T i)] (P : Source T)

def read : Tree T β → Bits → Option (ℕ × β)
  | .ret x, _ => some (0,x)
  | .ask i next, ω =>
      ((P i).read ω).bind fun a =>
        (read (next a.2) (skipBits a.1 ω)).map (fun b => (a.1 + b.1, b.2))

theorem ask_iff {i : ι} {f : T i → Tree T β} {ω : Bits} {q : ℕ} {y : β} :
    read P (.ask i f) ω = some (q,y) ↔
      ∃ a x b, (P i).read ω = some (a,x) ∧ read P (f x) (skipBits a ω) = some (b,y) ∧
        q = a+b := by
  constructor
  · intro h
    obtain ⟨⟨a,x⟩,ha,hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,z⟩,hz,he⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨_,_,_,ha,hz,rfl⟩
  · rintro ⟨a,x,b,ha,hb,rfl⟩
    simp [read,ha,hb]

theorem bind_iff {t : Tree T β} {f : β → Tree T γ} {ω : Bits} {q : ℕ} {y : γ} :
    read P (t.bind f) ω = some (q,y) ↔
      ∃ a x b, read P t ω = some (a,x) ∧ read P (f x) (skipBits a ω) = some (b,y) ∧
        q = a+b := by
  have h0 (ω : Bits) : skipBits 0 ω = ω := by funext i; simp [skipBits]
  have hadd (a b : ℕ) (ω : Bits) : skipBits b (skipBits a ω) = skipBits (a+b) ω :=
    funext fun i => congrArg ω (Nat.add_assoc _ _ _).symm
  induction t generalizing ω q with
  | ret z =>
    simp only [Tree.bind,read,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun h => ⟨0,z,q,⟨rfl,rfl⟩,by rw [h0]; exact h,by simp⟩,
      by rintro ⟨_,_,_,⟨rfl,rfl⟩,h,rfl⟩; simpa [h0] using h⟩
  | ask i next ih =>
    rw [Tree.bind,ask_iff]
    constructor
    · rintro ⟨a,x,b,ha,hb,rfl⟩
      obtain ⟨c,z,d,hc,hd,rfl⟩ := (ih x).mp hb
      rw [hadd] at hd
      exact ⟨a+c,z,d,(ask_iff P).mpr ⟨_,_,_,ha,hc,rfl⟩,hd,(Nat.add_assoc _ _ _).symm⟩
    · rintro ⟨a,x,b,ha,hb,rfl⟩
      obtain ⟨c,z,d,hc,hd,rfl⟩ := (ask_iff P).mp ha
      exact ⟨c,z,d+b,hc,(ih z).mpr ⟨d,x,b,hd,by rwa [hadd],rfl⟩,Nat.add_assoc _ _ _⟩

theorem determined (t : Tree T β) : PrefixDetermined (read P t) := by
  induction t with
  | ret x => intro _ _ _ _ h _; exact h
  | ask i next ih =>
    intro ω ω' q y h he
    obtain ⟨a,x,b,ha,hb,rfl⟩ := (ask_iff P).mp h
    exact (ask_iff P).mpr ⟨a,x,b,(P i).determined ha (fun j hj => he j (by omega)),
      ih x hb (fun j hj => he (a+j) (by omega)),rfl⟩

theorem All.read {t : Tree T β} {good : β → Prop} (h : All good t)
    {ω : Bits} {q : ℕ} {y : β} (he : Fresh.read P t ω = some (q,y)) : good y := by
  induction t generalizing ω q with
  | ret x => exact (Prod.mk.inj (Option.some.inj he)).2 ▸ (show good x from h)
  | ask i f ih =>
    obtain ⟨_,x,_,_,hx,_⟩ := (ask_iff P).mp he
    exact ih x (h x) hx

variable [∀ i, Nonempty (T i)]

noncomputable def online : Tree T β → Bits → β
  | .ret y, _ => y
  | .ask i next, ω => online (next ((P i).value ω)) ((P i).rest ω)

theorem agrees {t : Tree T β} {ω : Bits} {q : ℕ} {y : β}
    (h : read P t ω = some (q,y)) : online P t ω = y := by
  induction t generalizing ω q with
  | ret x => exact (Prod.mk.inj (Option.some.inj h)).2
  | ask i f ih =>
    obtain ⟨_,x,_,ha,hb,_⟩ := (ask_iff P).mp h
    simp only [online,PrefixSampler.value,PrefixSampler.rest,(P i).packet_read ha]
    exact ih x hb

variable [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

theorem done (t : Tree T β) : ∀ᵐ ω ∂coins, ∃ q, read P t ω = some (q,online P t ω) := by
  induction t with
  | ret x => exact Filter.Eventually.of_forall (fun _ => ⟨0,rfl⟩)
  | ask i next ih =>
    have hall : ∀ᵐ ω ∂coins, ∀ x : T i, ∃ q,
        read P (next x) ((P i).rest ω) = some (q,online P (next x) ((P i).rest ω)) := by
      rw [ae_all_iff]
      intro x
      have h := ih x
      rw [← (P i).rest_law] at h
      exact ae_of_ae_map (P i).measurable_rest.aemeasurable h
    filter_upwards [(P i).done, hall] with ω hω hx
    obtain ⟨q,x,hq⟩ := hω
    obtain ⟨r,hr⟩ := hx x
    refine ⟨q+r,(ask_iff P).mpr ⟨q,x,r,hq,?_,rfl⟩⟩
    simp only [online,PrefixSampler.rest,PrefixSampler.value,(P i).packet_read hq] at hr ⊢
    exact hr

def attempt (t : Tree T (Option β)) : Attempt β where
  read := read P t
  determined := determined P t
  done := (done P t).mono fun _ ⟨q,hq⟩ => ⟨q,_,hq⟩

end GraphicMI.Ram.Fresh
