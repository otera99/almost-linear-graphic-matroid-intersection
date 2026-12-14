module

public import GraphicMI.Ram.CentroidDfsData

/-!
# Linked-incidence DFS in Word RAM

The same incidence arrays and continuation words are reusable. A
component only requires output buffers of length its size minus one.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs

open LGraph TreeCuts Search Median EntryScan WordRAM WordRAM.Sep WordRAM.Std

wram_def visit (followP prependP testP : ℕ)
    (fuel,r,p,len,fst,src,dst,label,nxt,key,seen,a,ps,cs,ls) {
  top := mem[fst+r]
  mem[a+r] := 0
  mem[seen+r] := 1
  for i in 0 .. fuel {
    j := top-1
    x := mem[src+j]
    y := mem[dst+j]
    top := followP(nxt,a,j,x)
    z := testP(key,seen,p,y)
    if z {
      top := prependP(fst,a,y,top)
      mem[seen+y] := 1
      len := len-1
      mem[ps+len] := x
      mem[cs+len] := y
      mem[ls+len] := mem[label+j]
    }
  }
  return len
}

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (U : Finset (Fin n)) (r p : Fin n) (key : Fin n → Fin n)
  (adj : Fin n → List (Fin n)) (inc : Columns.Inc n m) (a v : Counts n)

def spec : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs,ys,zs) args =>
    ⨆ (fst : ℕ) (src : ℕ) (dst : ℕ) (label : ℕ) (nxt : ℕ) (g : ℕ)
      (seen : ℕ) (b : ℕ) (ps : ℕ) (cs : ℕ) (ls : ℕ),
    ⌜args = [budget adj U,r.val,p.val,U.card-1,fst,src,dst,label,nxt,g,seen,b,ps,cs,ls] ∧
      xs.length = U.card-1 ∧ ys.length = U.card-1 ∧ zs.length = U.card-1⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list src (names D.src) * Assn.list dst (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list g (names key) * Assn.list seen (List.ofFn v) * Assn.list b (List.ofFn a) *
    Assn.list ps xs * Assn.list cs ys * Assn.list ls zs
  post _ args ret :=
    let t := walk D adj (region key p) r a (budget adj U)
    ⨆ (fst : ℕ) (src : ℕ) (dst : ℕ) (label : ℕ) (nxt : ℕ) (g : ℕ)
      (seen : ℕ) (b : ℕ) (ps : ℕ) (cs : ℕ) (ls : ℕ),
    ⌜args = [budget adj U,r.val,p.val,U.card-1,fst,src,dst,label,nxt,g,seen,b,ps,cs,ls] ∧
      ret = 0⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list src (names D.src) * Assn.list dst (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list g (names key) * Assn.list seen (List.ofFn (doneFlags v U)) *
    Assn.list b (List.ofFn t.stack) *
    Assn.list ps (parent t.state.pairs) * Assn.list cs (child t.state.pairs) *
    Assn.list ls (Columns.labels inc t.state.pairs)

@[simp] theorem start_seen :
    List.ofFn (flags (walk D adj (region key p) r a 0).state v) = (List.ofFn v).set r.val 1 := by
  rw [set_word,start_mark v r adj]
  rfl

@[simp] theorem start_stack :
    List.ofFn (walk D adj (region key p) r a 0).stack = (List.ofFn a).set r.val 0 :=
  (set_word a r 0).symm

@[simp] theorem start_top :
    (walk D adj (region key p) r a 0).top = D.first r := rfl

@[simp] theorem start_pairs :
    (walk D adj (region key p) r a 0).state.pairs = [] := rfl

@[simp] theorem parent_zero : parent ([] : Pairs n) = [] := rfl
@[simp] theorem child_zero : child ([] : Pairs n) = [] := rfl
@[simp] theorem labels_zero : Columns.labels inc [] = [] := rfl

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3000 in
theorem visit_meets (ha : Incidence G T adj) (hr : r ∈ U) (hd : Represents D adj inc)
    (hi : ∀ x, key x = p ↔ x ∈ U) (hc : Connected G T U) (hz : ∀ x ∈ U, v x = 0)
    {P : Program} {w f followP prependP testP : ℕ} (hw : 1 < 2^w)
    (hp : P.procs[f]? = some (visit followP prependP testP))
    (hf : P.procs[followP]? = some follow)
    (hpr : P.procs[prependP]? = some prepend)
    (hte : P.procs[testP]? = some eligible) :
    Meets w P f ((spec D U r p key adj inc a v).withCost fun _ _ => 260*budget adj U+70) := by
  have he : ∀ x, region key p x = true ↔ x ∈ U := fun x => by simp [region,hi]
  have hs := names_length D.src
  have ht := names_length D.dst
  have hl : (List.ofFn D.label).length = k := List.length_ofFn
  have hfst : (List.ofFn D.first).length = n := List.length_ofFn
  have ha' : (List.ofFn a).length = n := List.length_ofFn
  have hv' : (List.ofFn v).length = n := List.length_ofFn
  have hr' := r.isLt
  sep_enter ⟨xs,ys,zs⟩
  iterate 3 sep_step
  simp only [List.getElem_ofFn,Fin.eta] at htop
  subst top
  sep_for (fun i (q : ℕ × ℕ × ℕ × ℕ) =>
    let t := walk D adj (region key p) r a i
    ⟨[budget adj U,r.val,p.val,U.card-1-t.state.pairs.length,fst,src,dst,label,nxt,g,seen,b,
      ps,cs,ls,t.top,i,q.1,q.2.1,q.2.2.1,q.2.2.2],i ≤ budget adj U,245*(budget adj U-i)+6,
    [Assn.list fst (List.ofFn D.first),Assn.list src (names D.src),Assn.list dst (names D.dst),
     Assn.list label (List.ofFn D.label),Assn.list nxt (List.ofFn D.next),
     Assn.list g (names key),Assn.list seen (List.ofFn (flags t.state v)),
     Assn.list b (List.ofFn t.stack),Assn.list ps (buf xs (parent t.state.pairs)),
     Assn.list cs (buf ys (child t.state.pairs)),Assn.list ls (buf zs (Columns.labels inc t.state.pairs))]⟩)
      with ⟨u₁,u₂,u₃,u₄⟩
  · let t := walk D adj (region key p) r a i
    have sound' := sound ha hr hd he hc a hhi.le
    obtain ⟨d,l,hq,htodo,_⟩ := sound'.fetch hc hhi
    have hfollow := follow_meets D t.stack (w := w) hf
    have hprepend := prepend_meets D t.stack (w := w) hpr
    have htest := test_meets key p t.state v hw (fun _ hh => hz _ ((hi _).mp hh)) hte
    have hdx : (names D.src)[d.val] = (D.src d).val := by simp [names]
    have hdy : (names D.dst)[d.val] = (D.dst d).val := by simp [names]
    have hdl : (List.ofFn D.label)[d.val] = branchId m (Indexed.edgeTo inc (D.dst d) (D.src d)) :=
      by simpa using hd.labels d
    have hdv := d.isLt
    have hty := (D.dst d).isLt
    sep_step
    rw [hq,Nat.add_sub_cancel] at hj
    subst j
    iterate 2 sep_step
    rw [hdx] at hx
    rw [hdy] at hy
    subst x y
    sep_step from d
    sep_step from (D.dst d)
    rw [walk,advance _ _ hq htodo]
    sep_step
    · have hnew : fresh (region key p) t.state (D.dst d) := by
        by_contra hn
        simp [hn] at hz_1
        omega
      have hroom := sound'.room ((he _).mp hnew.1) hnew.2
      have hfl : (List.ofFn (flags t.state v)).length = n := List.length_ofFn
      have hxp : (parent t.state.pairs).length < xs.length := by
        rw [parent_length,h]
        exact Nat.lt_sub_of_add_lt hroom
      have hyp : (child t.state.pairs).length < ys.length := by
        rw [child_length,h_1]
        exact Nat.lt_sub_of_add_lt hroom
      have hzp : (Columns.labels inc t.state.pairs).length < zs.length := by
        rw [Columns.labels_len,h_2]
        exact Nat.lt_sub_of_add_lt hroom
      have hxx := buf_size hxp.le
      have hyy := buf_size hyp.le
      have hzz := buf_size hzp.le
      have hlx := parent_length t.state.pairs
      have hly := child_length t.state.pairs
      have hlz := Columns.labels_len inc t.state.pairs
      dsimp only [t] at hxx hyy hzz hlx hly hlz
      rw [ite_eq_left hnew]
      sep_step from (D.dst d,resume D t.stack d)
      sep_run
      · rw [set_word,mark v t.state (push adj (D.dst d) l) ((D.src d,D.dst d)::t.state.pairs)]
      · exact buf_put hxp (by rw [parent_length,h]; unfold t; omega) _
      · exact buf_put hyp (by rw [child_length,h_1]; unfold t; omega) _
      · rw [hdl]
        exact buf_put hzp (by rw [Columns.labels_len,h_2]; unfold t; omega) _
    · have hold : ¬ fresh (region key p) t.state (D.dst d) := by
        intro hn
        simp [hn] at hz_1
        omega
      rw [ite_eq_right hold]
      sep_run
  · obtain ⟨hv,hl'⟩ := completed v a ha hr hd he hc
    sep_run <;> apply buf_full <;> simp [hl',h,h_1,h_2]

end GraphicMI.Ram.CentroidRoots.Dfs
