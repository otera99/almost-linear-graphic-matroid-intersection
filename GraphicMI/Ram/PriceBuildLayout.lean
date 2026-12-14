module

public import GraphicMI.Ram.PriceBuildPack

/-! Write the support, costs, lookup columns, transshipment table,
auxiliary arrays and header of the price-driver input. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

wram_def layout (build labelP : ℕ) (buf,src,flow,s,t,n,p,m,N,B) {
  q := p+p+n
  b := buf+m
  c := b+m
  u := c+m+(n+1+2*(n+1)+(n+1))
  v := u+q
  y := v+q
  dst := y+q+q
  len := build(dst,src,flow,u,v,y,n,p,N*B)
  z := labelP(s,t,flow,buf,b,c,m,p,B)
  stop := dst+len*3
  mem[stop] := N
  mem[stop+1] := len
  mem[stop+2] := n
  mem[stop+3] := N*B
  mem[stop+4] := q
  mem[stop+5] := n+1
  mem[stop+7] := B
  mem[stop+8] := m
  return stop+9
}

variable {m n p : ℕ} (R : Rows p) (x : Fin p → ℕ) (V : Rows (p+p+n))
  (N B : ℕ) (a : Fin m → ℤ) (F : Finset (Fin m))

def layoutSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (buf : ℕ) (src : ℕ) (flow : ℕ) (s : ℕ) (t : ℕ),
    ⌜args = [buf,src,flow,s,t,n,p,m,N,B] ∧ 15 < 2^w ∧ src+p*15 < 2^w ∧
      buf+packSize m n p < 2^w ∧ N*B < 2^w⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) *
    Assn.list s (Perturb.signs (fun i => -a i)) * Assn.list t (Perturb.mags (fun i => -a i)) *
    Assn.free buf (packSize m n p)
  post _ args r := ⨆ (buf : ℕ) (src : ℕ) (flow : ℕ) (s : ℕ) (t : ℕ),
    ⌜args = [buf,src,flow,s,t,n,p,m,N,B] ∧ r = buf+packSize m n p⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) *
    Assn.list s (Perturb.signs (fun i => -a i)) * Assn.list t (Perturb.mags (fun i => -a i)) *
    Assn.list buf (packed R x V N B a F)

def layoutCost (m n p : ℕ) := surfaceCost n p + 110*m + 300

set_option maxHeartbeats 2000000 in
theorem layout_meets {w f build labelP : ℕ} {prog : Program}
    (hp : prog.procs[f]? = some (layout build labelP))
    (hm : Meets w prog build ((surfaceSpec R x V w (N*B)).withCost fun _ _ => surfaceCost n p))
    (hl : Meets w prog labelP ((labelSpec B a x F w).withCost fun _ _ => 110*m+25)) :
    Meets w prog f ((layoutSpec R x V N B a F w).withCost fun _ _ => layoutCost m n p) := by
  sep_enter z with hw hs hb hu
  have hpack := hb
  unfold packSize scratch at hpack
  have hlen := size_table (n := n) R x
  have hsiz : scratch n = n+1+2*(n+1)+(n+1) := rfl
  have he := open_packed (m := m) (n := n) (p := p) buf
  dsimp only at he
  rw [hlen,hsiz] at he
  sep_apply he
  iterate 7 sep_step
  subst_vars
  sep_step from ()
  sep_step from ()
  subst_vars
  sep_step
  subst_vars
  iterate 8 sep_step
  have hj := close_packed R x V N B a F buf
  dsimp only [scratch] at hj
  sep_apply hj
  unfold layoutCost
  sep_run
  unfold packSize
  omega

end GraphicMI.Ram.PriceBuild
