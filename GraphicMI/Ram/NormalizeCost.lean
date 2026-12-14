module

public import GraphicMI.Ram.NormalizeMask
public import GraphicMI.Ram.ConcreteRecords

/-! Keep the global sign and magnitude columns for indexed perturbations,
and make a compact copy in the same order for the final price solver. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep Child

wram_def costs (packP : ℕ) (m,sg,sz,mask,out) {
  c := packP(m,sg,mask,out)
  j := packP(m,sz,mask,out+c)
  return c
}

variable {m w f packP : ℕ} {p : Program} (S : Finset (Fin m)) (a : Fin m → ℤ)

def costSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (sg : ℕ) (sz : ℕ) (mask : ℕ) (out : ℕ),
    ⌜args = [m,sg,sz,mask,out] ∧ out+2*m < 2^w⌝ *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.list mask (Restrict.bitmap S) * Assn.free out (2*m)
  post _ args c := ⨆ (sg : ℕ) (sz : ℕ) (mask : ℕ) (out : ℕ),
    ⌜args = [m,sg,sz,mask,out] ∧ c = S.card⌝ *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.list mask (Restrict.bitmap S) * (negCosts (a ∘ Restrict.index S) (out,out+S.card)).mem

def signCells (i : Fin m) := Perturb.sign (-a i)
def magCells (i : Fin m) := (-a i).natAbs

theorem packed_costs (out : ℕ) :
    Assn.list out (filtered S (signCells a)) *
    Assn.list (out+S.card) (filtered S (magCells a)) =
    (negCosts (a ∘ Restrict.index S) (out,out+S.card)).mem := rfl

set_option maxHeartbeats 1200000 in
theorem costs_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some (costs packP))
    (hg : p.procs[packP]? = some gather) :
    Meets w p f ((costSpec S a w).withCost fun _ _ => 120*m+100) := by
  have hc : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have ha := gather_meets S (signCells a) hw hg
  sep_enter ghost with hx
  sep_apply show Assn.list sg (Perturb.signs (-a)) = Assn.list sg (data (signCells a)) from rfl
  sep_step from (2*m)
  clear ha
  have ha := gather_meets S (magCells a) hw hg
  sep_apply show Assn.list sz (Perturb.mags (-a)) = Assn.list sz (data (magCells a)) from rfl
  sep_step from (2*m-S.card)
  subst_vars
  sep_apply packed_costs S a out
  sep_run

end GraphicMI.Ram.Normalize
