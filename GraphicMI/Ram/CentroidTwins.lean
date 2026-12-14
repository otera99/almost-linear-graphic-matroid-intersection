module

public import GraphicMI.Ram.CentroidHeads

/-! Emit both orientations of each selected edge in a single increasing
mask scan. One-based labels are the labels used by the row writer. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs.Lists

open LGraph TreeCuts Search Median EntryScan WordRAM WordRAM.Sep WordRAM.Std
open GraphicMI.Ram.CentroidRoots.Prefix

wram_def expand (m,src,dst,flag,l,r,a) {
  k := 0
  for i in 0 .. m {
    if mem[flag+i] {
      x := mem[src+i]
      y := mem[dst+i]
      mem[l+k] := y
      mem[r+k] := x
      mem[a+k] := i+1
      mem[l+(k+1)] := x
      mem[r+(k+1)] := y
      mem[a+(k+1)] := i+1
      k := k+2
    }
  }
  return k
}

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℕ)

def arr (f : Dart n m → ℕ) (xs : List ℕ) (i : ℕ) :=
  (both G (kept a i)).map f ++ xs.drop (2*count a i)

@[simp] theorem arr_zero (f : Dart n m → ℕ) (xs : List ℕ) : arr G a f xs 0 = xs := by
  simp [arr,both,kept]

theorem arr_full (f : Dart n m → ℕ) (xs : List ℕ) (h : xs.length = 2*count a m) :
    arr G a f xs m = List.ofFn (fun i => f ((both G (kept a m)).get i)) := by
  rw [arr,← h,List.drop_length,List.append_nil]
  simpa only [List.ofFn_get,Function.comp_def] using
    (List.map_ofFn (f := (both G (kept a m)).get) (g := f))

theorem arr_size (f : Dart n m → ℕ) (xs : List ℕ) (i : ℕ)
    (h : 2*count a i ≤ xs.length) : (arr G a f xs i).length = xs.length := by
  rw [arr,List.length_append,List.length_map,both_len,List.length_drop]
  exact Nat.add_sub_of_le h

theorem twice (xs ys : List ℕ) (a b : ℕ) (h : ys.length+1 < xs.length) :
    ((ys ++ xs.drop ys.length).set ys.length a).set (ys.length+1) b =
      (ys ++ [a,b]) ++ xs.drop (ys.length+2) := by
  rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.drop_eq_getElem_cons (by omega),
    List.set_cons_zero,List.set_append_right _ _ (by omega),Nat.add_sub_cancel_left,
    List.set_cons_succ,List.drop_eq_getElem_cons h,List.set_cons_zero,List.append_assoc]
  rfl

theorem arr_hit (f : Dart n m → ℕ) (xs : List ℕ) (i : ℕ) (hi : i < m)
    (hx : a ⟨i,hi⟩ ≠ 0) (h : 2*count a i+1 < xs.length) :
    let e : Fin m := ⟨i,hi⟩
    ((arr G a f xs i).set (2*count a i) (f ⟨G.dst e,G.src e,e⟩)).set (2*count a i+1)
      (f ⟨G.src e,G.dst e,e⟩) = arr G a f xs (i+1) := by
  have hb : ((both G (kept a i)).map f).length = 2*count a i := by
    rw [List.length_map,both_len]
    rfl
  rw [arr,arr,count_hit a i hi hx,kept_succ a i hi,ite_eq_right hx,
    show both G (kept a i ++ [⟨i,hi⟩]) = both G (kept a i) ++ twin G ⟨i,hi⟩ by simp [both],
    List.map_append,Nat.mul_add,Nat.mul_one,← hb]
  exact twice _ _ _ _ (by omega)

def col₁ (d : Dart n m) := d.src.val
def col₂ (d : Dart n m) := d.dst.val
def col₃ (d : Dart n m) := d.label.val+1

def expandSpec : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs,ys,zs) args =>
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (l : ℕ) (r : ℕ) (b : ℕ),
    ⌜args = [m,src,dst,flag,l,r,b] ∧ xs.length = 2*count a m ∧
      ys.length = 2*count a m ∧ zs.length = 2*count a m⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list flag (List.ofFn a) * Assn.list l xs * Assn.list r ys * Assn.list b zs
  post _ args ret :=
    let D := data (both G (kept a m))
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (l : ℕ) (r : ℕ) (b : ℕ),
    ⌜args = [m,src,dst,flag,l,r,b] ∧ ret = 2*count a m⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list flag (List.ofFn a) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list b (List.ofFn D.label)

set_option maxHeartbeats 1700000 in
theorem expand_meets {P : Program} {w f : ℕ} (hw : 2 < 2^w) (hm : 2*m < 2^w)
    (hp : P.procs[f]? = some expand) :
    Meets w P f ((expandSpec G a).withCost fun _ _ => 118*m + 22) := by
  have hs := names_length G.src
  have hd := names_length G.dst
  have hl : (List.ofFn a).length = m := List.length_ofFn
  sep_enter ⟨xs,ys,zs⟩
  sep_step
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[m,src,dst,flag,l,r,b,2*count a i,i,q.1,q.2],i ≤ m,105*(m-i)+6,
      [Assn.list src (names G.src), Assn.list dst (names G.dst), Assn.list flag (List.ofFn a),
       Assn.list l (arr G a col₁ xs i),Assn.list r (arr G a col₂ ys i),
       Assn.list b (arr G a col₃ zs i)]⟩) with ⟨u,v⟩
  · have he := count_le a i
    have he' := count_le a m
    sep_step
    · have hx : a ⟨i,hhi⟩ ≠ 0 := by simpa using hcond
      have hc : count a i < count a m := (at_hit a hx).choose
      have hh := count_hit a i hhi hx
      have hl₁ := arr_size G a col₁ xs i (by omega)
      have hl₂ := arr_size G a col₂ ys i (by omega)
      have hl₃ := arr_size G a col₃ zs i (by omega)
      sep_run
      all_goals subst x y
      all_goals try simp only [names,List.getElem_ofFn]
      · exact arr_hit G a col₁ xs i hhi hx (by omega)
      · exact arr_hit G a col₂ ys i hhi hx (by omega)
      · exact arr_hit G a col₃ zs i hhi hx (by omega)
    · have hx : a ⟨i,hhi⟩ = 0 := by simpa using hcond
      have hh := count_skip a i hhi hx
      sep_run <;> simp [arr,hh,kept_succ a i hhi,hx]
  · sep_run
    · exact arr_full G a col₁ xs h
    · exact arr_full G a col₂ ys h_1
    · exact arr_full G a col₃ zs h_2

end GraphicMI.Ram.CentroidRoots.Dfs.Lists
