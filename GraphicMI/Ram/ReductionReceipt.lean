module

public import GraphicMI.Ram.ReductionFlow
public import GraphicMI.CentroidBilling

/-! The embedded solver returns the flow selected by the trial policy.
This argument uses uniqueness of RAM evaluation on a fixed tape.
There is no uniqueness premise for the optimizer. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM MinCostFlow FlowDriver

variable {p Q : Program} {c D N t : ℕ}
    {V A : Type*} [Fintype A] [DecidableEq V] (o : CodeOrder V A) (L : CostNetwork V A)

theorem same_output {w i j : ℕ} {xs ys zs : List ℕ} {ω : ℕ → Bool}
    (a : RunsTo w p xs ω ys i) (b : RunsTo w p xs ω zs j) : ys = zs ∧ i = j := by
  obtain ⟨_,_,ha,rfl⟩ := runsTo_iff_exists_runs.mp a
  obtain ⟨_,_,hb,rfl⟩ := runsTo_iff_exists_runs.mp b
  obtain ⟨_,rfl,rfl⟩ := ha.det hb
  exact ⟨rfl,rfl⟩

omit [Fintype A] [DecidableEq V] in
theorem same_flow {f g : A → ℕ} {i j : ℕ}
    (a : o.Runs L p c N f i) (b : o.Runs L p c N g j) : f = g := by
  have h := (same_output (a fun _ => false) (b fun _ => false)).1
  simp only [result,List.cons.injEq,true_and] at h
  funext e
  obtain ⟨x,rfl⟩ := (L.arcIndex o.nodes o.arcs).surjective e
  rw [← L.arcValues_get o.nodes o.arcs f x,← L.arcValues_get o.nodes o.arcs g x]
  simp only [h]

noncomputable def answer (Q : Program) (c D N : ℕ) :=
  o.dispatch L (prog Q c) (scale D+4) N

def Receipt (Q : Program) (c D N t : ℕ) :=
  let r := answer o L Q c D N
  Hosted Q c D N [] (o.instanceOf L) (L.output o.nodes o.arcs r.flow) t ∧
    o.Delivered L (prog Q c) (scale D+4) (widthBound D) N r.time ∧ r.time ≤ t

theorem receipt {g : A → ℕ} (hg : L.Minimizes g)
    (hh : Hosted Q c D N [] (o.instanceOf L) (L.output o.nodes o.arcs g) t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N)
    (hd : Q.IsDeterministic) :
    Receipt o L Q c D N t := by
  obtain ⟨hw,hr⟩ := hh.fixed (L.output_readback o.nodes o.arcs hg.1.1) hN
  obtain ⟨s,hs,hst⟩ := hr (fun _ => false)
  have ha : o.Runs L (prog Q c) (scale D+4) N g s :=
    runsTo_of_deterministic (deterministic hd c) hs
  obtain ⟨hx,ht⟩ := o.dispatched L (prog Q c) (scale D+4) N ⟨g,hg,ha⟩
  have he := same_flow o L ha hx
  rw [he] at hh
  exact ⟨hh,⟨hw,hx⟩,ht.trans hst⟩

end GraphicMI.Ram.Reduction
