module

public import GraphicMI.Ram.ColorLabels

/-! One directed edge per original label suffices for the path closure. -/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open LGraph ColorPublisher Twin

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    (B : G.Blocks k S) (e : Fin m)

def orient (c : ℕ) (x y u v : Fin n) (a b : ℕ) : Fin n × Fin n :=
  if c = 0 then (x,y)
  else if b < a then (u,v)
  else if a < b then (v,u)
  else (x,x)

noncomputable def arrow (f : Fin m) :=
  let R := graph (merged B e)
  orient (atRow B k f) (G.src e) (G.dst e) (G.src f) (G.dst f)
    (visit R e (R.src f)) (visit R e (R.dst f))

noncomputable def down : LGraph (Fin n) (Fin m) := ⟨fun f => (arrow B e f).1,
  fun f => (arrow B e f).2⟩

theorem missing {f : Fin m} (hf : f ∉ S) : arrow B e f = (G.src e,G.dst e) := by
  simp [arrow,orient,(absent B f).mpr hf]

variable {d : ℕ → ℕ}

theorem goes (h : Twin.Stamps e (merged B e) d) {f : Fin m} {i : Fin k}
    (hf : f ∈ B.assign i) :
    arrow B e f = orient (i.val+1) (G.src e) (G.dst e) (G.src f) (G.dst f)
      (d (node G e i (G.src f))) (d (node G e i (G.dst f))) := by
  simp only [arrow,h.src,h.dst,(active B i f).mpr hf]
  simp only [merged,value_eq B e G.src hf,value_eq B e G.dst hf]

theorem earlier (h : Twin.Stamps e (merged B e) d) {i : Fin k} {z y : Fin n}
    (ha : G.Earlier (B.assign i) (d ∘ node G e i) z y) :
    ∃ f, arrow B e f = (z,y) := by
  obtain ⟨⟨f,hf,he⟩,hlt⟩ := ha
  refine ⟨f,?_⟩
  rw [goes B e h hf]
  simp only [Function.comp_apply] at hlt
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [orient,hlt]
  · simp [orient,hlt,hlt.asymm]

theorem closed (h : Twin.Stamps e (merged B e) d) {U : Finset (Fin n)}
    (hx : G.src e ∈ U) (hy : G.dst e ∈ U)
    (hc : B.Closed (fun i => d ∘ node G e i) U) (f : Fin m)
    (hz : (down B e).src f ∈ U) : (down B e).dst f ∈ U := by
  simp only [down] at hz ⊢
  by_cases hf : f ∈ S
  · obtain ⟨i,hi⟩ := (B.covers f).mp hf
    rw [goes B e h hi] at hz ⊢
    simp only [orient,Nat.succ_ne_zero,ite_false] at hz ⊢
    split at hz
    next h₁ =>
      rw [ite_eq_left h₁]
      exact hc i _ hz _ ⟨⟨f,hi,.inl ⟨rfl,rfl⟩⟩,h₁⟩
    next h₁ =>
      rw [ite_eq_right h₁]
      split at hz
      next h₂ =>
        rw [ite_eq_left h₂]
        exact hc i _ hz _ ⟨⟨f,hi,.inr ⟨rfl,rfl⟩⟩,h₂⟩
      next h₂ => rw [ite_eq_right h₂]; exact hx
  rw [missing B e hf]
  exact hy

noncomputable def height :=
  Flood.height (down B e).src (down B e).dst (G.src e)

noncomputable def witness := Finset.univ.filter fun x => 0 < height B e x

@[simp] theorem mem (x : Fin n) : x ∈ witness B e ↔ 0 < height B e x :=
  by simp [witness]

theorem dense (hm : G.MaximumPacking k S) (hg : G.Loopless) (he : e ∉ S) :
    G.Dense k (witness B e) := by
  obtain ⟨d,h⟩ := stamps e (merged B e)
  have ho : Flood.Order (down B e).src (down B e).dst (G.src e) (height B e) := Flood.order ..
  refine B.closure_dense hm hg he (discovery B e h) _ ((mem B e _).mpr ho.root) ?_ ?_ ?_
  · have hdest := ho.forward e
    simp only [down,missing B e he] at hdest
    exact (mem B e _).mpr (hdest ho.root)
  · intro i z hz y ha
    obtain ⟨f,hf⟩ := earlier B e h ha
    have hdest := ho.forward f
    simp only [down,hf] at hdest
    exact (mem B e y).mpr (hdest ((mem B e z).mp hz))
  · intro U hx hy hc z hz
    exact ho.least (· ∈ U) hx (closed B e h hx hy hc) z ((mem B e z).mp hz)

end GraphicMI.Ram.ColorPath
