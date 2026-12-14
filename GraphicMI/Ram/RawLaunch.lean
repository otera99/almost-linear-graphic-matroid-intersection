module

public import GraphicMI.Ram.RawLayout

/-! The deterministic entry computes all dimensions before preparing
the compact graphs, masks, immutable roots and signed costs. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup Normalize Child

wram_def launch (dim prepareP : ℕ) (m,s,t,u,v,sg,sz,base,N,b,A) {
  z := dim(N,b,A,1,1,base+1+3*m)
  c := prepareP(m,s,t,u,v,sg,sz,base+1+3*m+11)
  return c
}

def launchCode (f : ℕ) :=
  [launch (f+1) (f+6)] ++ (TrialParams.block (f+1) ++ Normalize.code (f+6))

theorem no_rand (f : ℕ) : ∀ s ∈ launchCode f, s.NoRand := by
  intro s hs
  simp only [launchCode,List.mem_append,List.mem_singleton] at hs
  rcases hs with rfl|hs|hs
  · wram_no_rand
  · exact TrialParams.no_rand _ _ hs
  simp only [Normalize.code,Normalize.block,bootBlock,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    wram_no_rand

variable {n r m N b A W d f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)

noncomputable def launchSpec (N b A W : ℕ) : Spec Unit where
  pre _ args := ⌜args = [m,x.s,x.t,x.u,x.v,x.sg,x.sz,x.base,N,b,A] ∧ x.seed m < 2^W⌝ * before G H a x W
  post _ args c := ⌜args = [m,x.s,x.t,x.u,x.v,x.sg,x.sz,x.base,N,b,A] ∧ c = (live G H).card⌝ * initial G H a x N b A W

def launchCost (m c b W : ℕ) := TrialParams.time b W + total m c + 80

theorem linked (hp : p.HasAt f (launchCode f)) :
    p.HasAt (f+1) (TrialParams.block (f+1)) ∧ p.HasAt (f+6) (Normalize.code (f+6)) := by
  have h : p.HasAt (f+1) (TrialParams.block (f+1) ++ Normalize.code (f+6)) := tail_at hp
  exact ⟨head_at h,tail_at h⟩

set_option maxHeartbeats 2600000 in
theorem launch_meets (hN : 2 ≤ N) (hA : A ≤ N^d)
    (hw : TrialParams.width N b d ≤ W) (hw' : 36 < 2^W)
    (hp : p.HasAt f (launchCode f)) :
    Meets W p f ((launchSpec G H a x N b A W).withCost fun _ _ =>
      launchCost m (live G H).card b W) := by
  have h0 : p.procs[f]? = some (launch (f+1) (f+6)) := hp.head
  have hd := TrialParams.compute_meets (linked hp).1 hN hA (by decide : 0 < 1)
    (by decide : 0 < 1) (by omega) (by omega) hw
  have hn := prepare_meets G H a hw' (linked hp).2
  sep_enter ghost with hx
  have hwork : x.work m < 2^W := by unfold Addr.seed at hx; omega
  have h₁ : x.base+1+3*m+11 < 2^W := hwork
  have h₂ : x.base+1+3*m+11+needed m < 2^W := by
    unfold needed
    rw [← Nat.add_assoc]
    exact hx
  sep_apply (before.eq_def G H a x W)
  sep_apply (input.eq_def G H a x)
  sep_apply (original.eq_def G H x)
  have hs := split_free x hwork
  unfold Addr.work Addr.hdr at hs
  sep_apply hs
  sep_step from ()
  sep_step from ()
  have he := initial.eq_def G H a x N b A W
  unfold original Addr.seed Addr.work Addr.hdr at he
  sep_apply he.symm
  sep_run
  unfold launchCost
  omega

end GraphicMI.Ram.Raw
