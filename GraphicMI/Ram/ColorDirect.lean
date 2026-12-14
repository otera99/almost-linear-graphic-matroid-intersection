module

public import GraphicMI.Ram.ColorDense
public import GraphicMI.Ram.ColorScan

/-! Build the two columns of the closure graph by comparing discovery times. -/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open LGraph ColorPublisher Twin WordRAM WordRAM.Sep WordRAM.Std

variable {n m k w f : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    {p : Program} (B : G.Blocks k S) (e : Fin m)

wram_def direct (m,x,y,s,t,c,a,b,d,u,v) {
  for i in 0 .. m {
    g := x
    h := x
    if mem[c+i] {
      j := mem[a+i]
      l := mem[b+i]
      r := mem[d+j]
      z := mem[d+l]
      if z < r {
        g := mem[s+i]
        h := mem[t+i]
      } else {
        if r < z {
          g := mem[t+i]
          h := mem[s+i]
        }
      }
    } else {
      h := y
    }
    mem[u+i] := g
    mem[v+i] := h
  }
  return 0
}

noncomputable def lifts := graph (merged B e)
noncomputable def stamps := List.ofFn (visit (lifts B e) e)
@[simp] theorem stamps_length : (stamps B e).length = size (merged B e) := List.length_ofFn

noncomputable def directSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (c : ℕ) (a : ℕ) (b : ℕ) (d : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [m,(G.src e).val,(G.dst e).val,s,t,c,a,b,d,u,v]⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) * Assn.list c (colors B) *
    Assn.list a (srcCells (lifts B e)) * Assn.list b (dstCells (lifts B e)) *
    Assn.list d (stamps B e) * Assn.free u m * Assn.free v m
  post _ args ret := ⨆ (s : ℕ) (t : ℕ) (c : ℕ) (a : ℕ) (b : ℕ) (d : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [m,(G.src e).val,(G.dst e).val,s,t,c,a,b,d,u,v] ∧ ret = 0⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells (down B e)) * Assn.list v (dstCells (down B e))

theorem src_val {r : ℕ} (R : LGraph (Fin r) (Fin m)) (i : Fin m) :
    (srcCells R)[i.val]'(by simp) = (R.src i).val := by simp [srcCells]

theorem dst_val {r : ℕ} (R : LGraph (Fin r) (Fin m)) (i : Fin m) :
    (dstCells R)[i.val]'(by simp) = (R.dst i).val := by simp [dstCells]

theorem direct_at (i : Fin m) :
    let R := lifts B e
    let a := (srcCells R)[i.val]'(by simp)
    let b := (dstCells R)[i.val]'(by simp)
    let u := (srcCells G)[i.val]'(by simp)
    let v := (dstCells G)[i.val]'(by simp)
    let p := (srcCells (down B e))[i.val]'(by simp)
    let q := (dstCells (down B e))[i.val]'(by simp)
    a < (stamps B e).length ∧ b < (stamps B e).length ∧
    (if (colors B)[i.val]'(by simp) = 0 then (p = (G.src e).val ∧ q = (G.dst e).val)
      else if (stamps B e).getD b 0 < (stamps B e).getD a 0 then p=u ∧ q=v
      else if (stamps B e).getD a 0 < (stamps B e).getD b 0 then p=v ∧ q=u
      else p = (G.src e).val ∧ q = (G.src e).val) := by
  dsimp only
  simp only [src_val,dst_val,color_get]
  have hs : ((lifts B e).src i).val < (stamps B e).length := by simp
  have ht : ((lifts B e).dst i).val < (stamps B e).length := by simp
  refine ⟨hs,ht,?_⟩
  rw [List.getD_eq_getElem _ _ hs,List.getD_eq_getElem _ _ ht]
  simp only [stamps,List.getElem_ofFn,Fin.eta,down,arrow,orient,lifts]
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem zeros (u m : ℕ) : Assn.free u m = Assn.list u (List.replicate m 0) := rfl

set_option maxHeartbeats 3800000 in
theorem direct_meets (hp : p.procs[f]? = some direct) (hw : 1 < 2^w) :
    Meets w p f ((directSpec B e).withCost fun _ _ => 150*m+30) := by
  have hs := src_length G
  have ht := dst_length G
  have hc := colors_length B
  have ha := src_length (lifts B e)
  have hb := dst_length (lifts B e)
  have hu := src_length (down B e)
  have hv := dst_length (down B e)
  have hq := List.length_replicate (n := m) (a := (0:ℕ))
  sep_enter ghost
  sep_apply zeros u m
  sep_apply zeros v m
  sep_for (fun i (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[m,(G.src e).val,(G.dst e).val,s,t,c,a,b,d,u,v,i,p.1,p.2.1,p.2.2.1,p.2.2.2.1,
      p.2.2.2.2.1,p.2.2.2.2.2],i ≤ m,135*(m-i)+8,
      [Assn.list s (srcCells G),Assn.list t (dstCells G),Assn.list c (colors B),
       Assn.list a (srcCells (lifts B e)),Assn.list b (dstCells (lifts B e)),
       Assn.list d (stamps B e),
       Assn.list u ((srcCells (down B e)).take i ++ (List.replicate m 0).drop i),
       Assn.list v ((dstCells (down B e)).take i ++ (List.replicate m 0).drop i)]⟩)
      with ⟨g₀,h₀,j₀,l₀,r₀,z₀⟩
  · obtain ⟨h1,h2,h3⟩ := direct_at B e ⟨i,hhi⟩
    dsimp only at h1 h2 h3
    rw [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2] at h3
    split_ifs at h3 <;> sep_run
    all_goals
      refine set_take_append_drop (by omega) (by omega) ?_
      omega
  · sep_run

end GraphicMI.Ram.ColorPath
