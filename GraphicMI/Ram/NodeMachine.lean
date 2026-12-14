module

public import GraphicMI.Ram.NodeRun

/-! Instantiate the recursive dispatcher. Both the unit-profit child
call and the weighted root use the same deterministic flow code. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM WordRAM.Sep TrialSetup CentroidRoots FlowDriver Fresh
open scoped ENNReal

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {p Q : Program} {c D N b d ℓ w f J M A env sg sz : ℕ} {δ : ℝ}
    (s : Settings N b d w) (h : ForestRound.Ready Q c D N b d ℓ w δ)
    (hQ : Q.IsDeterministic) (hA : A ≤ N^d) (ha : 1 ≤ A)
    (he : env+4 < 2^w) (hJ : J ≤ (N+2)^4)

def ones (M : ℕ) := fun _ : Fin M => (1:ℤ)

def workspace (M env sg sz N b A : ℕ) := environment env sg sz N b A (ones M)

theorem flat_workspace : Flat (workspace M env sg sz N b A) := by
  unfold workspace environment
  repeat' first | apply Flat.list | apply Flat.mul

include h hQ hA ha he hJ in
theorem recursive (hp : p.HasAt f (code Q c f)) :
    Driver.Node s A (prog Q c) (scale D+4) p f env (workspace M env sg sz N b A)
      M (ForestRound.exponent D) J (stride N b A) (charge N b w ℓ δ) := by
  intro m n k mp x out j G X id hid hm hmp hx hn hk hu hj ho st args hf q τ ω r hw hv hmem htape I
  let z : Place := ⟨env,sg,sz,mp,x,out⟩
  let ix : Fin m → Fin M := fun i => ⟨id i,hid i⟩
  have hab : ∀ i, (ones M i).natAbs ≤ A := fun _ => ha
  obtain ⟨y,t,last,hr,ht,hpos,hregs,⟨hl,hs⟩,hpost⟩ := invoke s h hp hQ z X (ones M) ix false hA hab he hm hmp hx hn hk hu
    (hj.trans hJ) ho τ htape (ω := ω) r hw hv hmem rfl
  exact ⟨y,t,last,hr,ht,hpos,hregs,hl,hs,hpost⟩

def driver (Q : Program) (c f : ℕ) := Driver.code f (f+5) ++ code Q c (f+5)

theorem driver_parts (hp : p.HasAt f (driver Q c f)) :
    p.HasAt f (Driver.code f (f+5)) ∧ p.HasAt (f+5) (code Q c (f+5)) :=
  ⟨head_at hp,tail_at hp⟩

noncomputable def machine (M sg sz : ℕ)
    (hp : p.HasAt f (driver Q c f)) (hh : ForestRound.Ready Q c D N b d ℓ w δ)
    (hQ : Q.IsDeterministic) (hA : A ≤ N^d) (ha : 1 ≤ A)
    (he : env+4 < 2^w) (hJ : J ≤ (N+2)^4) : Driver.Machine N b A where
  w := w
  d := d
  s := ⟨hh.allow.1,hh.setup⟩
  Q := prog Q c
  c := scale D+4
  p := p
  f := f
  sample := f+5
  env := env
  P := workspace M env sg sz N b A
  M := M
  D := ForestRound.exponent D
  J := J
  B := stride N b A
  T := charge N b w ℓ δ
  node := recursive _ hh hQ hA ha he hJ (driver_parts hp).2
  instructions := (driver_parts hp).1
  flat := flat_workspace
  width := lt_trans (by decide) (constant hh)
  room := capacity hh hJ

end GraphicMI.Ram.ScaledTrial.Node
