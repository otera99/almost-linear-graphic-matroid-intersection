module

public import GraphicMI.Ram.PriceLinkPlaced
public import GraphicMI.Ram.ForestPlace
public import GraphicMI.Ram.ForestCost

/-! Rebuild each centroid matrix from its current mask and the initial
representatives. Generate a candidate even if its eventual test fails. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction
open Project (pad)
open ForestRound (cut cut_eq next_eq source)

wram_def forest (hier go : ℕ)
    (m,n,r,H,o,h,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,base,B,a,b) {
  c := H*n
  d := H*r
  p1 := base+c
  b1 := p1+c
  x := b1+c
  e2 := base+(3*c+(3*n+8*m+12*c))
  p2 := e2+d
  b2 := p2+d
  y := b2+d
  z := e2+(3*d+(3*r+8*m+12*d))
  u := hier(H,n,m,i,j1,f1,root1,base,p1,b1,x)
  u := hier(H,r,m,i2,j2,f2,root2,e2,p2,b2,y)
  endPos := go(m,n,r,H,o,h,N,i,j1,f1,base,p1,b1,i2,j2,f2,e2,p2,b2,s,t,z,B,a,b)
  return endPos
}

def forestCode (Q Q' : Program) (c c' f : ℕ) :=
  let go := f+1+(HierarchyRAM.code (f+1)).length
  [forest (f+1) go] ++ (HierarchyRAM.code (f+1) ++ allocCode Q Q' c c' go)

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
    (ht : G.SpanningForest T) (hu : H.SpanningForest U)
    (C : CostBuffer m) (a : Fin m → ℤ) (z : ℕ × ℕ) (B : ℕ)

def scratch (n r m N base : ℕ) := Project.finish (ForestRound.next n r m N base) (pad m N)

theorem room.start_lt {I : Instance} {c pos W : ℕ} (h : room I c pos W) : pos < 2^W :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h)

theorem discard {s m N : ℕ} {K : LGraph (Fin s) (Fin m)}
    {S : Finset (Fin m)} (L : Side K S N) (x : ℕ) :
    Wire.produced L x ≤ Assn.gc := by
  unfold Wire.produced SideBuffer.mem Wire.extra
  apply Assn.NoDebt.le_gc
  repeat' first | apply Assn.NoDebt.mul | apply Assn.noDebt_list

noncomputable def forestSpec (I : Instance) (c c' W : ℕ) (ys : List ℕ) : Spec Unit where
  pre _ args :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,base,B,z.1,z.2] ∧
      room (pairData L R C 1 1 0 0) c (scratch n r m N base) W ∧
      room I c' (next (pairData L R C 1 1 0 0) c (scratch n r m N base)) W⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (negCosts a z).mem * Assn.free base (2^W-base)
  post _ args v :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,base,B,z.1,z.2] ∧
      v = next I c' (next (pairData L R C 1 1 0 0) c (scratch n r m N base))⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (negCosts a z).mem *
    Assn.list (payloadAddr (ForestRound.next n r m N base) m N) ys * Assn.free v (2^W-v)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 3500 in
theorem forest_meets {p : Program} {W f hier go c c' t t₁ t₂ : ℕ} {I : Instance} {xs ys : List ℕ}
    (hp : p.procs[f]? = some (forest hier go))
    (h1 : Meets W p hier ((HierarchyRAM.spec X ht W).withCost fun _ _ => t₁))
    (h2 : Meets W p hier ((HierarchyRAM.spec Y hu W).withCost fun _ _ => t₂))
    (hgo : Meets W p go ((allocSpec (X.stage ht) (Y.stage hu) C a z B I c c' W xs ys).withCost
      fun _ _ => t)) :
    Meets W p f ((forestSpec X Y ht hu C a z B I c c' W ys).withCost fun _ _ =>
      t+t₁+t₂+200) := by
  have hold := fun _ : True => h2
  clear h2
  sep_enter u with hpos hpos'
  unfold scratch at hpos hpos'
  have hsm := room.start_lt hpos
  unfold Project.finish at hsm
  have hh : ForestRound.next n r m N base < 2^W := by omega
  have hw : 12 < 2^W := by unfold pad at hsm; omega
  have hx : base+cells n N+cells n N+cells n N+HierarchyRAM.space n m (cells n N) < 2^W :=
    by unfold ForestRound.next at hh; omega
  have hy : cut n m N base+cells r N+cells r N+cells r N+HierarchyRAM.space r m (cells r N) < 2^W :=
    by unfold ForestRound.next at hh; unfold cut; omega
  have he := next_eq n r m N base
  have he' := cut_eq n m N base
  have hc : levels N*n = cells n N := rfl
  have hd : levels N*r = cells r N := rfl
  have hsp := ForestRound.space hh
  rw [he,he'] at hsp
  rw [he'] at hy
  have hw' := hh
  rw [he] at hw'
  sep_apply hsp
  sep_apply (source X ht i j1 f1).symm
  sep_apply (source Y hu i2 j2 f2).symm
  iterate 10 sep_step
  subst_vars
  sep_step from ()
  clear h1
  have h2 := hold trivial
  sep_step from ()
  rw [he] at hpos hpos'
  sep_step from ()
  sep_apply discard (X.stage ht) ((base+(3*(levels N*n)+(3*n+8*m+12*(levels N*n)))+
    (3*(levels N*r)+(3*r+8*m+12*(levels N*r))))+2)
  sep_apply discard (Y.stage hu) ((base+(3*(levels N*n)+(3*n+8*m+12*(levels N*n)))+
    (3*(levels N*r)+(3*r+8*m+12*(levels N*r))))+2+pad m N)
  sep_apply source X ht i j1 f1
  sep_apply source Y hu i2 j2 f2
  rw [← hc,← hd] at he
  have hhout := congrArg (fun b => payloadAddr b m N) he
  have hhout' := congrArg (fun a => Assn.list a ys) hhout.symm
  conv_lhs at hhout' => unfold payloadAddr
  sep_apply hhout'
  sep_run
  unfold scratch
  rwa [he]

end GraphicMI.Ram.PriceLink
