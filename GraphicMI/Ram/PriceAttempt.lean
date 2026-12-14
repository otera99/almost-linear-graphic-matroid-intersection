module

public import GraphicMI.Ram.PriceLinkForest
public import GraphicMI.Ram.PriceAcceptBoth

/-! Complete the final ordinary round by testing its own bitmap on both
inputs. The zero/one acceptance bit is stored at the original frontier.
Rejection has the same heap interface and time bound as acceptance. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction
open Project (pad)

wram_def attempt (go both : ℕ)
    (m,n,r,H,o,h,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,base,B,a,b) {
  endPos := go(m,n,r,H,o,h,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,base+1,B,a,b)
  c := H*n
  d := H*r
  x := base+1+(3*c+(3*n+8*m+12*c))+(3*d+(3*r+8*m+12*d))
  u := (m+H*m+1)*512
  out := x+2+u+u+u+u+u
  v := both(n,r,m,i,j1,i2,j2,out,endPos)
  mem[base] := v
  return endPos+((m+m+m+m+2*n)+(m+m+m+m+2*r))
}

def attemptCode (Q Q' : Program) (c c' f : ℕ) :=
  [attempt (f+9) (f+1)] ++ (PriceAccept.code (f+1) ++ forestCode Q Q' c c' (f+9))

def output (n r m N base : ℕ) := payloadAddr (ForestRound.next n r m N (base+1)) m N

def verifySpace (n r m : ℕ) := PriceAccept.space n m + PriceAccept.space r m

variable {n r m N W d j : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
    (ht : G.SpanningForest T) (hu : H.SpanningForest U)
    (C : CostBuffer m) (a : Fin m → ℤ) (z : ℕ × ℕ) (B : ℕ)
    (cert : Certified (Fin m))

noncomputable def attemptSpec (W d j : ℕ) : Spec Unit where
  pre _ args :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,base,B,z.1,z.2] ∧
      base ≤ frontier N d j⌝ *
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
      v ≤ frontier N d (j+6) ∧ output n r m N base+3*m ≤ v⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (negCosts a z).mem *
    (base ↦ SplitCheck.bit (G.Forest cert.forest ∧ H.Forest cert.forest)) *
    Assn.list (output n r m N base) (SplitCheck.payload (Equiv.refl _) B cert) *
    Assn.free v (2^W-v)

def Layout (I J : Instance) (c c' n r m N W d j : ℕ) :=
  ∀ base ≤ frontier N d j,
    let start := scratch n r m N (base+1)
    let pos := next J c' (next I c start)
    room I c start W ∧ room J c' (next I c start) W ∧
      pos+verifySpace n r m < 2^W ∧ pos+verifySpace n r m ≤ frontier N d (j+6)

theorem split_tail {W a b : ℕ} (h : a+b < 2^W) :
    Assn.free a (2^W-a) = Assn.free a b * Assn.free (a+b) (2^W-(a+b)) := by
  rw [← Assn.free_add']
  congr 1
  omega

theorem anchors {W a : ℕ} (h : a+1 < 2^W) :
    Assn.free a (2^W-a) = (a ↦ 0) * Assn.free (a+1) (2^W-(a+1)) := by
  rw [← Assn.free_succ]
  congr 1
  omega

theorem payload_end {I J : Instance} {c c' base : ℕ} :
    output n r m N base + 3*m ≤ next J c' (next I c (scratch n r m N (base+1))) := by
  have h (K : Instance) (d a : ℕ) : a ≤ next K d a :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  refine le_trans ?_ ((h I c (scratch n r m N (base+1))).trans (h J c' _))
  unfold output payloadAddr scratch Project.finish pad
  omega

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 3200 in
theorem attempt_meets {p : Program} {f go both c c' t : ℕ} {I : Instance}
    (hp : p.procs[f]? = some (attempt go both))
    (h1 : Meets W p go ((forestSpec X Y ht hu C a z B I c c' W
      (SplitCheck.payload (Equiv.refl _) B cert)).withCost fun _ _ => t))
    (h2 : Meets W p both ((PriceAccept.spec G H B cert W).withCost fun _ _ =>
      PriceAccept.budget n r m))
    (hl : Layout (pairData (X.stage ht) (Y.stage hu) C 1 1 0 0) I c c' n r m N W d j) :
    Meets W p f ((attemptSpec X Y ht hu C a z B cert W d j).withCost fun _ _ =>
      t+PriceAccept.budget n r m+220) := by
  sep_enter u with hb
  obtain ⟨hpos,hpos',hend,hend'⟩ := hl base hb
  have hsm := room.start_lt hpos
  unfold scratch Project.finish ForestRound.next at hsm
  have hbase : base+1 < 2^W := by omega
  have hw : 512 < 2^W := by unfold pad at hsm; omega
  have hpay := payload_end (n := n) (r := r) (m := m) (N := N) (base := base)
    (I := pairData (X.stage ht) (Y.stage hu) C 1 1 0 0) (J := I) (c := c) (c' := c')
  have hsmall : output n r m N base + m + m < 2^W := by omega
  sep_apply anchors hbase
  sep_step from ()
  subst endPos
  sep_apply split_tail hend
  have he : output n r m N base =
      base+1+(3*(levels N*n)+(3*n+8*m+12*(levels N*n)))+
        (3*(levels N*r)+(3*r+8*m+12*(levels N*r)))+2+
        pad m N+pad m N+pad m N+pad m N+pad m N := by
    rw [output,payloadAddr,ForestRound.next_eq]
  have hpadeq : pad m N = (m+levels N*m+1)*512 := rfl
  rw [hpadeq] at he
  rw [he] at hsmall
  have hrow := congrArg (fun b => Assn.list b (SplitCheck.payload (Equiv.refl _) B cert)) he
  have hrow' := hrow
  conv_lhs at hrow => unfold output
  sep_apply hrow
  iterate 5 sep_step
  subst_vars
  have hs : ∀ (p : ℕ), Assn.list p (EntryScan.names G.src) = Assn.list p (srcCells G) := fun _ => rfl
  have ht' : ∀ (p : ℕ), Assn.list p (EntryScan.names G.dst) = Assn.list p (dstCells G) := fun _ => rfl
  have hs₂ : ∀ (p : ℕ), Assn.list p (EntryScan.names H.src) = Assn.list p (srcCells H) := fun _ => rfl
  have ht₂ : ∀ (p : ℕ), Assn.list p (EntryScan.names H.dst) = Assn.list p (dstCells H) := fun _ => rfl
  sep_apply hs i
  sep_apply ht' j1
  sep_apply hs₂ i2
  sep_apply ht₂ j2
  unfold verifySpace at hend hend' ⊢
  rw [← Nat.add_assoc] at hend
  sep_step from ()
  sep_apply (hs i).symm
  sep_apply (ht' j1).symm
  sep_apply (hs₂ i2).symm
  sep_apply (ht₂ j2).symm
  sep_apply hrow'.symm
  unfold PriceAccept.space at hend hend' ⊢
  have hv := SplitCheck.bit_le (G.Forest cert.forest ∧ H.Forest cert.forest)
  subst v
  sep_run

end GraphicMI.Ram.PriceLink
