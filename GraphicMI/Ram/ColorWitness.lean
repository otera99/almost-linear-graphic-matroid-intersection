module

public import GraphicMI.Ram.ColorBuild
public import GraphicMI.Ram.ColorEmit

/-! Complete density extraction on compactly numbered vertices. -/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open WordRAM WordRAM.Sep LGraph ColorPublisher

wram_def extract (scanP buildP visitP emitP : ℕ) (m,n,s,c,h,out) {
  e := scanP(m,c)
  u := h+20*m
  a := u+m+m
  q := buildP(n,m,e,s,s+m,c,h,u,u+m)
  r := mem[s+e]
  q := visitP(n,m,u,u+m,r,a+n,a)
  q := emitP(m+m,s,a,out)
  return 0
}

def code (f : ℕ) :=
  [extract (f+1) (f+3) (f+15) (f+2),scan,emit] ++ arcCode (f+3)

variable {n m k w f : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    {p : Program} (B : G.Blocks k S) (e : Fin m)

noncomputable def spec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (c : ℕ) (h : ℕ) (out : ℕ),
    ⌜args = [m,n,s,c,h,out] ∧ s+m+m < 2^w ∧ h+29*m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G) * Assn.list c (colors B) *
    Assn.free h (29*m) * Assn.free out (m+m)
  post _ args z := ⨆ (s : ℕ) (c : ℕ) (h : ℕ) (out : ℕ),
    ⌜args = [m,n,s,c,h,out] ∧ z = 0⌝ * Assn.list out (bitmap G (witness B e))

theorem split (h : ℕ) (hn : n ≤ m+m) :
    let u := h+20*m
    let a := u+m+m
    Assn.free h (29*m) = Assn.free h (20*m) * Assn.free u m * Assn.free (u+m) m *
      Assn.free a n * Assn.free (a+n) (n+m+n) *
      Assn.free (a+n+(n+m+n)) (29*m-(20*m+m+m+n+(n+m+n))) := by
  dsimp only
  conv_lhs => rw [show 29*m = 20*m+(m+(m+(n+((n+m+n)+(29*m-(20*m+m+m+n+(n+m+n))))))) by omega]
  rw [Assn.free_add',Assn.free_add' (h+20*m),Assn.free_add' (h+20*m+m),
    Assn.free_add' (h+20*m+m+m),Assn.free_add' (h+20*m+m+m+n)]
  simp only [mul_assoc]

theorem join_ends (s : ℕ) : Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G) =
    Assn.list s (Flood.column (Density.ends G)) := by
  rw [Flood.column,Density.ends_columns,Assn.list_append,src_length]

def cost (m : ℕ) := Compact.cost (m+m)+2500*m+1000

set_option maxHeartbeats 2100000 in
theorem extract_meets (hp : p.HasAt f (code f)) (hw : 8 < 2^w)
    (hn : n*k+n+1 < 2^w) (hm : 4*m+2 < 2^w)
    (hs : n ≤ m+m) (he : find B m = e.val) :
    Meets w p f ((spec B e w).withCost fun _ _ => cost m) := by
  have h0 : p.procs[f]? = some (extract (f+1) (f+3) (f+15) (f+2)) := hp.head
  have h1 := scan_meets B (p := p) (f := f+1) (hp 1 (by simp [code])) (by omega : 1 < 2^w)
  have h2 := emit_meets B e (p := p) (f := f+2) (hp 2 (by simp [code])) (by omega : 1 < 2^w)
  have hb : p.HasAt (f+3) (arcCode (f+3)) := by unfold code at hp; exact tail_at hp
  have h3 := arrows_meets B e hb hw hn hm
  have h4 := Flood.run_meets (down B e).src (down B e).dst (G.src e)
    (flood_at hb) (by omega : n+m+2 < 2^w)
  have hs' := src_length G
  have hx := src_val G e
  sep_enter ghost with hv hh
  sep_apply split h hs
  sep_step from ()
  iterate 2 sep_step
  sep_step from ()
  sep_step
  sep_apply src_column (G := down B e) (h+20*m)
  sep_apply dst_column (G := down B e) (h+20*m+m)
  sep_step from ()
  sep_apply join_ends (G := G) s
  have ht (q : ℕ) : Assn.list q (List.ofFn (Flood.height (down B e).src (down B e).dst
      (G.src e))) = Assn.list q (List.ofFn (height B e)) := rfl
  sep_apply ht (h+20*m+m+m)
  sep_step from ()
  sep_run
  unfold cost arcCost; omega

end GraphicMI.Ram.ColorPath
