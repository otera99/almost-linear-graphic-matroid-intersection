module

public import GraphicMI.Ram.PriceBuildColumns
public import GraphicMI.Ram.PriceBuildPair

/-! Obtain all three input columns for the signed price routine. The
forest mask is copied from the last flow, immediately before its final
return arc. No external mask is required. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep PriceColumns CentroidRoots

variable {m p : ℕ}

def location (i : Fin m) := 1+i.val+2

def Chosen (x : Fin p → ℕ) (F : Finset (Fin m)) :=
  m+1 ≤ p ∧ ∀ i : Fin m, ∀ hi : p-(m+1)+i.val < p,
    x ⟨p-(m+1)+i.val,hi⟩ = if i ∈ F then 1 else 0

wram_def writeLabels (s,t,flow,a,b,c,m,p,B) {
  for i in 0 .. m {
    mem[a+i] := B+(1-mem[s+i])*mem[t+i]-mem[s+i]*mem[t+i]
    mem[b+i] := 1+i+2
    mem[c+i] := mem[flow+(p-(m+1)+i)]
  }
  return 0
}

variable (B : ℕ) (a : Fin m → ℤ) (x : Fin p → ℕ) (F : Finset (Fin m))

def words := SplitCheck.codes (Equiv.refl _) B a

def labelSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (flow : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [s,t,flow,u,v,c,m,p,B] ∧ m+3 < 2^w⌝ *
    Assn.list s (Perturb.signs (fun i => -a i)) * Assn.list t (Perturb.mags (fun i => -a i)) *
    Assn.list flow (List.ofFn x) * Assn.free u m * Assn.free v m * Assn.free c m
  post _ args r := ⨆ (s : ℕ) (t : ℕ) (flow : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [s,t,flow,u,v,c,m,p,B] ∧ r = 0⌝ *
    Assn.list s (Perturb.signs (fun i => -a i)) * Assn.list t (Perturb.mags (fun i => -a i)) *
    Assn.list flow (List.ofFn x) * Assn.list u (List.ofFn (words B a)) *
    Assn.list v (List.ofFn (location (m := m))) * Assn.list c (Restrict.bitmap F)

theorem shift_word (i : Fin m) :
    B+(1-Perturb.sign (-a i))*(-a i).natAbs - Perturb.sign (-a i)*(-a i).natAbs =
      words B a i := by
  simp only [words,SplitCheck.codes,Equiv.refl_apply,Perturb.sign]
  split <;> simp <;> omega

set_option maxHeartbeats 1600000 in
theorem labels_meets {w f : ℕ} {prog : Program} (hp : prog.procs[f]? = some writeLabels)
    (ha : ∀ i, B+(a i).natAbs < 2^w) (hx : Chosen x F) :
    Meets w prog f ((labelSpec B a x F w).withCost fun _ _ => 110*m+25) := by
  sep_enter z with hsize
  have hs := Perturb.signs_length (fun i => -a i)
  have ht := Perturb.mags_length (fun i => -a i)
  have hz : (List.ofFn x).length = p := List.length_ofFn
  have hp' := hx.1
  let pick := fun i : Fin m => if i ∈ F then 1 else 0
  sep_for fun i => ⟨[s,t,flow,u,v,c,m,p,B,i],i ≤ m,95*(m-i)+6,
    [Assn.list s (Perturb.signs (fun i => -a i)),Assn.list t (Perturb.mags (fun i => -a i)),
     Assn.list flow (List.ofFn x),Assn.list u (stage (fun _ => 0) (words B a) i),
     Assn.list v (stage (fun _ => 0) (location (m := m)) i),Assn.list c (stage (fun _ => 0) pick i)]⟩
  · have h₁ := stage_len (fun _ => 0) (words B a) i
    have h₂ := stage_len (fun _ => 0) (location (m := m)) i
    have h₃ := stage_len (fun _ => 0) pick i
    have hs' : (Perturb.signs (fun i => -a i))[i]'(by omega) = Perturb.sign (-a ⟨i,hhi⟩) :=
      by simp [Perturb.signs]
    have ht' : (Perturb.mags (fun i => -a i))[i]'(by omega) = (-a ⟨i,hhi⟩).natAbs :=
      by simp [Perturb.mags]
    have hf : (List.ofFn x)[p-(m+1)+i]'(by omega) = pick ⟨i,hhi⟩ := by
      rw [List.getElem_ofFn]
      exact hx.2 ⟨i,hhi⟩ _
    have hfit : B+(1-Perturb.sign (-a ⟨i,hhi⟩))*(-a ⟨i,hhi⟩).natAbs < 2^w ∧
        (1-Perturb.sign (-a ⟨i,hhi⟩))*(-a ⟨i,hhi⟩).natAbs < 2^w ∧
        Perturb.sign (-a ⟨i,hhi⟩)*(-a ⟨i,hhi⟩).natAbs < 2^w := by
      have := ha ⟨i,hhi⟩
      unfold Perturb.sign
      split <;> simp <;> omega
    rw [← hs',← ht'] at hfit
    sep_run
    all_goals
      try simp only [hs',ht',hf,shift_word]
      exact stage_set _ _ i hhi
  · simp only [stage_full]
    sep_run
  · simp only [stage_zero,List.ofFn_const,Assn.free]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))

variable {n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)

theorem chosen (g : Coupling.Arc (Fin m) L.scene.Arc R.scene.Arc → ℕ)
    (hg : ∀ i, g (Coupling.label i) ≤ 1) :
    Chosen (flow (L.pair R).order g) (Coupling.selected g) := by
  have he (i : Fin m) : ((L.pair R).order.arcs (Coupling.label i)).val =
      (L.pair R).order.m-(m+1)+i.val := by
    change L.order.m+(R.order.m+i.val) = L.order.m+(R.order.m+(m+1))-(m+1)+i.val
    omega
  have hm : m+1 ≤ (L.pair R).order.m := by
    change m+1 ≤ L.order.m+(R.order.m+(m+1))
    omega
  refine ⟨hm,fun i hi => ?_⟩
  have hk := hg i
  rw [← show (L.pair R).order.arcs (Coupling.label i) =
    ⟨(L.pair R).order.m-(m+1)+i.val,hi⟩ from Fin.ext (he i)]
  simp only [flow,Equiv.symm_apply_apply,Coupling.mem_selected]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h|h <;> simp [h] <;> exact h

end GraphicMI.Ram.PriceBuild
