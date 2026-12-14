module

public import GraphicMI.Ram.NormalizeSources

/-! Single entry for ordinary trials and their price certificates.
The input sign and magnitude columns encode the negated objective. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep CentroidRoots Child

wram_def prepare (run costP : ℕ) (m,s,t,u,v,sg,sz,base) {
  c := run(m,s,t,u,v,sg,sz,base)
  z := costP(m,sg,sz,base+2,base+(36*m+4))
  return c
}

def code (f : ℕ) := [prepare (f+2) (f+1),costs (f+5)] ++ block (f+2)

def total (m c : ℕ) := time m c + 120*m + 160
def needed (m : ℕ) := space m+2*m
def addresses (base m c : ℕ) := (base+space m,base+space m+c)

variable {m n r w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)

noncomputable def prepareSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ) (sg : ℕ) (sz : ℕ) (base : ℕ),
    ⌜args = [m,s,t,u,v,sg,sz,base] ∧ base+needed m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells H) * Assn.list v (dstCells H) *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.free base (2^w-base)
  post _ args c :=
    let S := live G H
    ⨆ (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ) (sg : ℕ) (sz : ℕ) (base : ℕ),
    ⌜args = [m,s,t,u,v,sg,sz,base] ∧ c = S.card⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells H) * Assn.list v (dstCells H) *
    (base ↦ vertices G S) * (base+1 ↦ vertices H S) *
    Assn.list (base+2) (Restrict.bitmap S) *
    TrialSetup.input (-a) (Restrict.index S) (trialPtr m sg sz base) *
    initialized (graph G S) (left base m) (left base m+2*m) *
    initialized (graph H S) (right base m) (right base m+2*m) *
    (negCosts (a ∘ Restrict.index S) (addresses base m S.card)).mem *
    Assn.free (base+space m+2*m) (2^w-(base+space m+2*m))

theorem block_at (hp : p.HasAt f (code f)) : p.HasAt (f+2) (block (f+2)) := tail_at hp

set_option maxHeartbeats 2000000 in
theorem prepare_meets (hw : 36 < 2^w) (hp : p.HasAt f (code f)) :
    Meets w p f ((prepareSpec G H a w).withCost fun _ _ => total m (live G H).card) := by
  have h0 : p.procs[f]? = some (prepare (f+2) (f+1)) := hp.head
  have h1 : p.procs[f+1]? = some (costs (f+5)) := hp.get (i := 1) (by simp [code])
  have h5 : p.procs[f+5]? = some gather := hp.get (i := 5) (by simp [code,block])
  have hr := main_meets G H (-a) (by omega : 17 < 2^w) (block_at hp)
  have hc := costs_meets (live G H) a (by omega : 1 < 2^w) h1 h5
  sep_enter ghost with hx
  unfold needed at hx
  have hs : base+space m < 2^w := by omega
  have hf : Assn.free (base+space m) (2^w-(base+space m)) =
      Assn.free (base+(36*m+4)) (2*m) *
      Assn.free (base+space m+2*m) (2^w-(base+space m+2*m)) := by
    unfold space at *
    rw [← Assn.free_add']
    congr 1
    omega
  sep_step from ()
  sep_apply hf
  have hd : base+(36*m+4)+2*m < 2^w := by unfold space at hx; omega
  sep_step from ()
  sep_apply (input_eq G H a sg sz base).symm
  sep_apply show (negCosts (a ∘ Restrict.index (live G H))
      (base+(36*m+4),base+(36*m+4)+(live G H).card)).mem =
      (negCosts (a ∘ Restrict.index (live G H)) (addresses base m (live G H).card)).mem from rfl
  sep_run
  unfold total
  omega

end GraphicMI.Ram.Normalize
