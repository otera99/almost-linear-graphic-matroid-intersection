module

public import GraphicMI.Ram.NormalizeMain
public import GraphicMI.Ram.NormalizeCost
public import GraphicMI.Ram.TrialSetup
public import GraphicMI.Ram.CentroidEntries

/-! The same increasing original-label embedding serves both compact
graphs and both weight representations. Only surviving rows must be
loopless for the representative arrays to give valid sources. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep CentroidRoots Child

variable {n r m N : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))

theorem kept (i : Fin (live G H).card) :
    G.Active H (Restrict.index (live G H) i) := by
  rw [← mem_live]
  have h : Restrict.index (live G H) i ∈ Finset.univ.map (Restrict.index (live G H)) :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  rwa [Restrict.index_image] at h

theorem loopless (S : Finset (Fin m)) (h : ∀ i, G.src (Restrict.index S i) ≠ G.dst (Restrict.index S i)) :
    (graph G S).Loopless := by
  obtain ⟨f,hf⟩ := local_presentation G S
  exact fun i he => h i ((hf.src i).symm.trans ((congrArg f he).trans (hf.dst i)))

theorem left_loopless : (graph G (live G H)).Loopless :=
  loopless _ _ (fun i => (kept G H i).1)

theorem right_loopless : (graph H (live G H)).Loopless :=
  loopless _ _ (fun i => (kept G H i).2)

noncomputable def columns (S : Finset (Fin m)) (x : ℕ) (X : Source (graph G S) N) :=
  let L := graph G S
  Assn.list x (EntryScan.names L.src) * Assn.list (x+S.card) (EntryScan.names L.dst) *
    (x+2*m ↦ (selected L S.card).card) *
    Assn.list (x+2*m+1) (TrialSetup.initial (selected L S.card)) *
    Assn.list (x+2*m+1+S.card) (column (vertices G S) X.roots)

theorem columns_le (S : Finset (Fin m)) (x : ℕ) (hl : (graph G S).Loopless) (hs : S.card ≤ N) :
    initialized (graph G S) x (x+2*m) ≤ ⨆ X : Source (graph G S) N, columns G S x X := by
  have h : rootsAt (graph G S) (x+2*m+1+S.card) ≤
      ⨆ D : Source (graph G S) N, Assn.list (x+2*m+1+S.card) (column (vertices G S) D.roots) := by
    rw [rootsAt,Assn.iSup_le_iff']
    intro r
    rw [Assn.pure_mul_le]
    intro hr
    exact Assn.le_iSup_of ⟨r,hr,hl,compact G S,by simpa using hs⟩ le_rfl
  unfold initialized
  refine le_trans (Assn.mul_le_mul_of_le le_rfl h) ?_
  rw [Assn.mul_iSup,Assn.iSup_le_iff']
  intro X
  refine Assn.le_iSup_of X ?_
  simp only [columns,TrialSetup.initial,bits_initial,mask_out]
  exact le_rfl

def trialPtr (m sg sz base : ℕ) : TrialSetup.Ptr :=
  ⟨sg,sz,base+2+m,base+space m+2*m,left base m+2*m+1,right base m+2*m+1,0,0⟩

theorem input_eq (a : Fin m → ℤ) (sg sz base : ℕ) :
    TrialSetup.input (-a) (Restrict.index (live G H)) (trialPtr m sg sz base) =
      Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
      Assn.list (base+2+m) (Perturb.indices (Restrict.index (live G H))) := rfl

theorem scores_eq (a : Fin m → ℤ) :
    TrialSetup.scores (-a) (Restrict.index (live G H)) true = a ∘ Restrict.index (live G H) := by
  funext i
  simp [TrialSetup.scores,Perturb.score]

end GraphicMI.Ram.Normalize
