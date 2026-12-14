module

public import GraphicMI.Ram.PackResult

/-! At budget one the comparison program always takes the direct branch,
including for a single edge. The result is the same on every random tape. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM

theorem single_exact {m n e γ : ℕ} (G : LGraph (Fin n) (Fin m)) (weight : Bool)
    (x : Fin m → ℝ) (N b R : ℕ) (code : List Stmt) (hγ : 2 ≤ γ) (hG : Raw.Names G m e) :
    let xs := words G weight N b 1
    wordSize γ xs ≤ Repeat.upper γ e * Ram.bits m ∧
    ∃ ys, Answer G 1 weight x ys ∧ ∀ ω, ∃ t ≤ queries m,
      Executed (compare weight x) (wordSize γ xs) (complete R code) xs ω ys t (queries m) := by
  obtain ⟨hq,_,_,hrank⟩ := comparison weight x
  let f : Fin m ≃ Fin m := Equiv.refl _
  let H := Compact.graph G f.toEmbedding Fin.val
  have hr (ω : Bits) := single_runs (keys G) H hq
    (Compact.compacted_graph G f.toEmbedding Fin.val) rfl hγ R code ω
  refine ⟨single_width hG le_rfl γ,Single.result (compare weight x) H,?_,fun ω => ?_⟩
  · obtain ⟨_,ht,_⟩ := hr (fun _ => false)
    obtain ⟨Z,hZ,hout⟩ := ((direct G hq _ hrank hγ R code 0).correct ht.1).1
    exact decode ⟨Z,optimal weight x hZ,hout⟩
  obtain ⟨t,ht,hc⟩ := hr ω
  exact ⟨t,hc,ht⟩

end GraphicMI.Ram.PackCompare
