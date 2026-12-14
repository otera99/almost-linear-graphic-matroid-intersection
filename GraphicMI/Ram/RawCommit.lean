module

public import GraphicMI.Ram.RawExpressions

/-! Commit the flag and the original-order certificate to the caller's
buffer, preserving all six original columns and the remaining free tail. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup Normalize PriceLink

wram_def commit (publishP : ℕ) (m,c,B,s,t,sg,sz,mask,src,base,tmp) {
  flag := publishP(m,c,B,s,t,sg,sz,mask,src,base+1,tmp)
  mem[base] := flag
  return flag
}

def commitCode (f : ℕ) := [commit (f+1)] ++ finalCode (f+1)

theorem commit_det (f : ℕ) : ∀ s ∈ commitCode f, s.NoRand := by
  intro s hs
  rcases List.mem_append.mp hs with hs|hs
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  exact Normalize.deterministic _ _ hs

variable {n r m N b A W f last : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)
  (C : Option (Certified (Fin (live G H).card)))

def closing (N b A W last : ℕ) :=
  let u := x.call m (live G H).card N b A
  input G H a x * (x.base ↦ 0) * Assn.free (x.base+1) (3*m) *
    Assn.list (x.work m+2) (Restrict.bitmap (live G H)) *
    Assn.list u.out (buffer A C) * (u.tmp ↦ status C) * Assn.free last (2^W-last)

def commitSpec (N b A W last : ℕ) : Spec Unit where
  pre _ args :=
    let u := x.call m (live G H).card N b A
    ⌜args = [m,(live G H).card,A,x.s,x.t,x.sg,x.sz,x.work m+2,u.out,x.base,u.tmp] ∧ x.base+1 < 2^W⌝ *
    closing G H a x C N b A W last
  post _ args v :=
    ⌜args = finalArgs m (live G H).card N b A x ∧ v = status C⌝ *
    after G H a x W A last (C.map (restore G H a))

theorem status_map : status (C.map (restore G H a)) = status C := by cases C <;> rfl

set_option maxHeartbeats 1700000 in
theorem commit_meets (ha : ∀ i, (a i).natAbs ≤ A) (hw : 1 < 2^W) (hb : 2*A < 2^W)
    (hp : p.HasAt f (commitCode f)) :
    Meets W p f ((commitSpec G H a x C N b A W last).withCost fun _ _ => 150*m+160) := by
  have h0 : p.procs[f]? = some (commit (f+1)) := hp.head
  have h1 := Normalize.publish_meets G H a C A ha hw hb
    (show p.HasAt (f+1) (finalCode (f+1)) from tail_at hp)
  sep_enter ghost with hbase
  have hc := closing.eq_def G H a x C N b A W last
  unfold input original at hc
  sep_apply hc
  sep_step from ()
  sep_step
  subst_vars
  have hx := after.eq_def G H a x W A last (C.map (restore G H a))
  rw [status_map] at hx
  unfold input original at hx
  sep_apply hx.symm
  sep_run

end GraphicMI.Ram.Raw
