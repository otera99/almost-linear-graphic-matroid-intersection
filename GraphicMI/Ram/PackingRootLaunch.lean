module

public import GraphicMI.Ram.PackingRootLayout

/-! Allocate the scaled dimensions, the sampling modulus and both compact
graphs in a single deterministic call. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup TrialDraw Normalize Child
open Raw (Addr)

wram_def launch (dim norm : ℕ) (m,s,t,u,v,sg,sz,base,N,b,A,k,l) {
  r := dim(N,b,A,k,l,base)
  mem[base+11] := r
  c := norm(m,s,t,u,v,sg,sz,base+12)
  return c
}

def launchCode (f : ℕ) :=
  [launch (f+1) (f+8)] ++ (ScaledTrial.headerCode (f+1) ++ Normalize.block (f+8))

theorem no_rand (f : ℕ) : ∀ s ∈ launchCode f, s.NoRand := by
  intro s hs
  simp only [launchCode,List.mem_append,List.mem_singleton] at hs
  rcases hs with rfl|hs|hs
  · wram_no_rand
  · exact ScaledTrial.header_no_rand _ _ hs
  simp only [Normalize.block,bootBlock,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    wram_no_rand

variable {n r m N b k l A W d f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)

def entryArgs (m N b A k l : ℕ) := x.args m N b A ++ [k,l]

noncomputable def launchSpec (N b A k l W : ℕ) : Spec Unit where
  pre _ args := ⌜args = [m,x.s,x.t,x.u,x.v,x.sg,x.sz,x.base,N,b,A,k,l] ∧ seed x m < 2^W⌝ *
    Raw.before G H a x W
  post _ _ c := ⌜c = (live G H).card⌝ * initial G H a x N b A k l W

def launchCost (m c b W : ℕ) := ScaledTrial.headerTime b W + Normalize.time m c + 80

theorem linked (hp : p.HasAt f (launchCode f)) :
    p.HasAt (f+1) (ScaledTrial.headerCode (f+1)) ∧ p.HasAt (f+8) (Normalize.block (f+8)) := by
  have h : p.HasAt (f+1) (ScaledTrial.headerCode (f+1) ++ Normalize.block (f+8)) := tail_at hp
  exact ⟨head_at h,tail_at h⟩

set_option maxHeartbeats 2400000 in
theorem launch_meets (s : Fresh.Settings N b d W) (hA : A ≤ N^d)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)
    (hw : 36 < 2^W) (hp : p.HasAt f (launchCode f)) :
    Meets W p f ((launchSpec G H a x N b A k l W).withCost fun _ _ =>
      launchCost m (live G H).card b W) := by
  have h0 : p.procs[f]? = some (launch (f+1) (f+8)) := hp.head
  have hd := ScaledTrial.header_meets (x := x.base) s hA hk hl uk ul (linked hp).1
  have hn := Normalize.main_meets G H (-a) (by omega : 17 < 2^W) (linked hp).2
  sep_enter ghost with hx
  have hwork : work x < 2^W := by unfold seed at hx; omega
  have h₁ : x.base+11 < 2^W := by unfold work at hwork; omega
  have h₂ : x.base+12 < 2^W := hwork
  have h₃ : x.base+12+Normalize.space m < 2^W := hx
  sep_apply (Raw.before.eq_def G H a x W)
  sep_apply (Raw.input.eq_def G H a x)
  sep_apply (Raw.original.eq_def G H x)
  have hs := split_free x hwork
  unfold work at hs
  sep_apply hs
  sep_step from ()
  sep_step
  sep_step from ()
  have he := initial.eq_def G H a x N b A k l W
  unfold Raw.input Raw.original seed work at he
  sep_apply he.symm
  sep_run
  unfold launchCost
  omega

end GraphicMI.Ram.PackingRoot
