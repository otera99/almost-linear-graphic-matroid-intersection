module

public import GraphicMI.Ram.CentroidLists
public import GraphicMI.Ram.CentroidDfsData

/-! Build the heads, links and exact incidence counts from the two
directed copies per selected edge. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs.Lists

open LGraph TreeCuts Search Median EntryScan WordRAM WordRAM.Sep WordRAM.Std

wram_def links (k,src,fst,nxt,deg) {
  for i in 0 .. k {
    j := k-1-i
    x := mem[src+j]
    mem[nxt+j] := mem[fst+x]
    mem[fst+x] := j+1
    mem[deg+x] := mem[deg+x]+1
  }
  return 0
}

variable {n m : ℕ} (xs : List (Dart n m))

def suffix (i : ℕ) := xs.drop (xs.length-i)
def degrees (x : Fin n) := (neighbors xs x).length
def todo (i : ℕ) := (List.ofFn (data xs).next).drop (xs.length-i)

@[simp] theorem suffix_nil : suffix xs 0 = [] := by simp [suffix]
@[simp] theorem suffix_all : suffix xs xs.length = xs := by simp [suffix]
@[simp] theorem todo_nil : todo xs 0 = [] := by simp [todo]
@[simp] theorem todo_all : todo xs xs.length = List.ofFn (data xs).next := by simp [todo]

theorem suffix_length {i : ℕ} (hi : i ≤ xs.length) : (suffix xs i).length = i := by
  rw [suffix,List.length_drop]; omega

theorem todo_length {i : ℕ} (hi : i ≤ xs.length) : (todo xs i).length = i := by
  rw [todo,List.length_drop,List.length_ofFn]; omega

theorem degrees_le (x : Fin n) : degrees xs x ≤ xs.length := by
  rw [degrees,neighbors,List.length_map]
  exact List.length_filter_le ..

theorem degrees_step (d : Dart n m) :
    degrees (d::xs) = Function.update (degrees xs) d.src (degrees xs d.src + 1) := by
  funext x
  by_cases he : x = d.src
  · subst x
    simp [degrees,neighbors]
  simp [degrees,neighbors,Function.update_of_ne he,Ne.symm he]

theorem step {i : ℕ} (hi : i < xs.length) :
    let j := xs.length-1-i
    let x := xs[j].src
    (List.ofFn (point xs (suffix xs i))).set x.val (j+1) =
      List.ofFn (point xs (suffix xs (i+1))) ∧
    (List.ofFn (degrees (suffix xs i))).set x.val (degrees (suffix xs i) x + 1) =
      List.ofFn (degrees (suffix xs (i+1))) ∧
    todo xs (i+1) = point xs (suffix xs i) x :: todo xs i := by
  let j := xs.length-1-i
  have hj : j < xs.length := by unfold j; omega
  have h₁ : xs.length-(i+1) = j := by unfold j; omega
  have h₂ : xs.length-i = j+1 := by unfold j; omega
  have hl := suffix_length xs hi.le
  have hh : suffix xs (i+1) = xs[j]::suffix xs i := by
    rw [suffix,h₁,List.drop_eq_getElem_cons hj,suffix,h₂]
  dsimp only
  rw [hh,point_cons _ _ _ (by omega),degrees_step,hl,h₂,set_word,set_word]
  refine ⟨rfl,rfl,?_⟩
  rw [todo,todo,h₁,h₂,List.drop_eq_getElem_cons (by simp [hj]),List.getElem_ofFn,suffix,h₂]
  rfl

@[simp] theorem zero_head :
    List.ofFn (point xs []) = List.replicate n 0 := by unfold point; simp [List.ofFn_const]
@[simp] theorem zero_degrees :
    List.ofFn (degrees ([] : List (Dart n m))) = List.replicate n 0 := by
  unfold degrees neighbors
  simp [List.ofFn_const]

def spec : Spec (List ℕ) where
  pre ys args :=
    ⨆ (src : ℕ) (fst : ℕ) (nxt : ℕ) (deg : ℕ),
    ⌜args = [xs.length,src,fst,nxt,deg] ∧ ys.length = xs.length⌝ *
    Assn.list src (names (data xs).src) * Assn.list fst (List.replicate n 0) *
    Assn.list nxt ys * Assn.list deg (List.replicate n 0)
  post _ args ret :=
    ⨆ (src : ℕ) (fst : ℕ) (nxt : ℕ) (deg : ℕ),
    ⌜args = [xs.length,src,fst,nxt,deg] ∧ ret = 0⌝ *
    Assn.list src (names (data xs).src) * Assn.list fst (List.ofFn (data xs).first) *
    Assn.list nxt (List.ofFn (data xs).next) * Assn.list deg (List.ofFn (degrees xs))

set_option maxHeartbeats 1400000 in
theorem links_meets {P : Program} {w f : ℕ} (hw : 1 < 2^w) (hk : xs.length < 2^w)
    (hp : P.procs[f]? = some links) :
    Meets w P f ((spec xs).withCost fun _ _ => 86*xs.length + 20) := by
  have hs := names_length (data xs).src
  sep_enter ys
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[xs.length,src,fst,nxt,deg,i,q.1,q.2],i ≤ xs.length,75*(xs.length-i)+6,
      [Assn.list src (names (data xs).src),Assn.list fst (List.ofFn (point xs (suffix xs i))),
       Assn.list nxt (buf ys (todo xs i)),Assn.list deg (List.ofFn (degrees (suffix xs i)))]⟩)
      with ⟨u,v⟩
  · let j := xs.length-1-i
    have hj : j < xs.length := by unfold j; omega
    have hx : (names (data xs).src)[j] = xs[j].src.val := by simp [names,data]
    have hlt := xs[j].src.isLt
    have hl := suffix_length xs hhi.le
    have ht := todo_length xs hhi.le
    have hd := degrees_le (suffix xs i) xs[j].src
    have hf : (List.ofFn (point xs (suffix xs i))).length = n := List.length_ofFn
    have hg : (List.ofFn (degrees (suffix xs i))).length = n := List.length_ofFn
    have hdeg : (List.ofFn (degrees (suffix xs i)))[xs[j].src.val] =
        degrees (suffix xs i) xs[j].src := by simp
    have hb := buf_size (xs := ys) (ys := todo xs i) (by omega)
    obtain ⟨s₁,s₂,s₃⟩ := step xs hhi
    dsimp only [j] at hx hlt hd hdeg
    sep_step
    subst j_1
    sep_step
    rw [hx] at hx_1
    subst x
    sep_run
    rw [s₃,List.getElem_ofFn,Fin.eta]
    exact buf_put (by omega) (by omega) _
  · have hl : (List.ofFn (data xs).next).length = xs.length := List.length_ofFn
    sep_run
    all_goals first | (rw [suffix_all]; rfl) | (rw [todo_all]; exact buf_full (hl.trans h.symm))

end GraphicMI.Ram.CentroidRoots.Dfs.Lists
