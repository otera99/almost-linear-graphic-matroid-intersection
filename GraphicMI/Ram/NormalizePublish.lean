module

public import GraphicMI.Ram.NormalizeMerge
public import GraphicMI.Ram.PricePublish

/-! Pass through rejection and restore an accepted certificate in the
original label order. The flag and compact payload are preserved. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep

wram_def publish (mergeP : ℕ) (m,c,B,s,t,sg,sz,mask,src,out,tmp) {
  if mem[tmp] {
    z := mergeP(m,c,B,s,t,sg,sz,mask,src,out)
  }
  return mem[tmp]
}

def finalCode (f : ℕ) := [publish (f+1),merge]

variable {n r m w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
  (a : Fin m → ℤ) (C : Option (Certified (Fin (live G H).card))) (B : ℕ)

def publishSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (sg : ℕ) (sz : ℕ) (mask : ℕ) (src : ℕ) (out : ℕ) (tmp : ℕ),
    ⌜args = [m,(live G H).card,B,s,t,sg,sz,mask,src,out,tmp]⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.list mask (Restrict.bitmap (live G H)) *
    Assn.list src (PriceLink.buffer B C) * Assn.free out (3*m) * (tmp ↦ PriceLink.status C)
  post _ args v := ⨆ (s : ℕ) (t : ℕ) (sg : ℕ) (sz : ℕ) (mask : ℕ) (src : ℕ) (out : ℕ) (tmp : ℕ),
    ⌜args = [m,(live G H).card,B,s,t,sg,sz,mask,src,out,tmp] ∧ v = PriceLink.status C⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.list mask (Restrict.bitmap (live G H)) *
    Assn.list src (PriceLink.buffer B C) *
    Assn.list out (PriceLink.buffer B (C.map (restore G H a))) * (tmp ↦ PriceLink.status C)

set_option maxHeartbeats 1400000 in
theorem publish_meets (ha : ∀ i, (a i).natAbs ≤ B) (hw : 1 < 2^w) (hb : 2*B < 2^w)
    (hp : p.HasAt f (finalCode f)) :
    Meets w p f ((publishSpec G H a C B).withCost fun _ _ => 150*m+100) := by
  have h0 : p.procs[f]? = some (publish (f+1)) := hp.head
  have h1 : p.procs[f+1]? = some merge := hp.get (i := 1) (by simp [finalCode])
  cases C with
  | none =>
    sep_enter ghost
    have hbit : PriceLink.status (none : Option (Certified (Fin (live G H).card))) = 0 := rfl
    simp only [PriceLink.buffer,Assn.free]
    sep_run
  | some cert =>
    have hg := merge_meets G H a cert B ha hw hb h1
    sep_enter ghost
    have hbit : PriceLink.status (some cert) = 1 := rfl
    simp only [PriceLink.buffer]
    sep_step
    sep_step from ()
    sep_run

theorem deterministic (f : ℕ) : ∀ s ∈ finalCode f, s.NoRand := by
  intro s hs
  simp only [finalCode,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> wram_no_rand

end GraphicMI.Ram.Normalize
