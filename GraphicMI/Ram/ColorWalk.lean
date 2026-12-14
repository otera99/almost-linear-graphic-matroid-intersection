module

public import GraphicMI.Ram.ColorDFS
public import GraphicMI.Ram.ColorPrep

/-! RAM directed search from one arbitrary vertex, including isolated roots. -/

@[expose] public section
namespace GraphicMI.Ram.Flood
open WordRAM WordRAM.Sep

variable {n m w f : ℕ} (src dst : Fin m → Fin n) (r : Fin n)

wram_def traverse (n,m,b,root,head,link,prev,time) {
  top := root+1
  mem[time+root] := 1
  for i in 0 .. n+m {
    if top {
      x := top-1
      p := mem[head+x]
      if p {
        mem[head+x] := mem[link+(p-1)]
        y := mem[b+(p-1)]
        if mem[time+y] == 0 {
          mem[prev+y] := top
          mem[time+y] := i+2
          top := y+1
        }
      } else {
        top := mem[prev+x]
      }
    }
  }
  return 0
}

def traverseSpec : Spec Unit where
  pre _ args := ⨆ (b : ℕ) (h : ℕ) (l : ℕ) (u : ℕ) (t : ℕ), ⌜args = [n,m,b,r.val,h,l,u,t]⌝ *
    Assn.list b (column dst) * Assn.list h (heads (build src m).adj) *
    Assn.list l (List.ofFn (build src m).links) * Assn.free u n * Assn.free t n
  post _ args z := ⨆ (b : ℕ) (h : ℕ) (l : ℕ) (u : ℕ) (t : ℕ), ⌜args = [n,m,b,r.val,h,l,u,t] ∧ z = 0⌝ *
    Assn.list b (column dst) * Assn.list t (List.ofFn (height src dst r))

theorem stack_exists {xs : List (Fin n)} (h : ptr xs ≠ 0) :
    ∃ x ys, xs = x :: ys ∧ ptr xs = x.val+1 := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x ys => exact ⟨_,_,rfl,rfl⟩

theorem ptr_zero {xs : List (Fin n)} (h : ptr xs = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => simp [ptr] at h

theorem edge_at {s : Config n m} {x : Fin n} (hx : ptr s.stack = x.val+1) :
    (heads s.todo)[ptr s.stack-1]'(by rw [hx,Nat.add_sub_cancel,heads,List.length_ofFn]; exact x.isLt)
      = ptr (s.todo x) := by simp [heads,hx]

theorem edge_next {s : Config n m} {x : Fin n} {e : Fin m} {es : List (Fin m)} {i : ℕ}
    (v : Valid src dst r i s) (hx : ptr s.stack = x.val+1) (he : s.todo x = e :: es)
    {j : ℕ} (hj : j = e.val) :
    (heads s.todo).set (ptr s.stack-1)
      ((List.ofFn (build src m).links)[j]'(by simp [hj])) = heads (consume s x es).todo := by
  have hc := v.edges x
  rw [he] at hc
  subst j
  simp only [hx,Nat.add_sub_cancel,List.getElem_ofFn,Fin.eta,hc.1]
  exact heads_set ..

theorem prev_at {s : Config n m} {x : Fin n} {xs : List (Fin n)} {i : ℕ}
    (v : Valid src dst r i s) (hx : ptr s.stack = x.val+1) (hs : s.stack = x :: xs) :
    (List.ofFn s.prev)[ptr s.stack-1]'(by simp [hx]) = ptr xs := by
  have hc := v.stack
  rw [hs] at hc
  simpa [hx] using (show s.prev x = ptr xs from hc.1)

set_option maxHeartbeats 3000000 in
theorem traverse_meets {prog : Program} (hp : prog.procs[f]? = some traverse)
    (hm : n+m+2 < 2^w) :
    Meets w prog f ((traverseSpec src dst r).withCost fun _ _ => 150*(n+m)+40) := by
  have hb := column_length dst
  have hl : (List.ofFn (build src m).links).length = m := List.length_ofFn
  have hw := r.isLt
  sep_enter ghost
  have ht := clear (m := n)
  have hv : Assn.free t n = Assn.list t (List.ofFn fun _ : Fin n => 0) :=
    congrArg (Assn.list t) ht
  sep_apply hv
  have hu : Assn.free u n = Assn.list u (List.ofFn (walk src dst r 0).prev) :=
    congrArg (Assn.list u) ht
  sep_apply hu
  have hi : (List.ofFn fun _ : Fin n => (0:ℕ)).set r.val 1 =
      List.ofFn (walk src dst r 0).time := write _ _ _
  have hz₀ : (List.ofFn fun _ : Fin n => (0:ℕ)).length = n := List.length_ofFn
  iterate 2 sep_step
  sep_for (fun i (z : ℕ × ℕ × ℕ) =>
    let s := walk src dst r i
    ⟨[n,m,b,r.val,h,l,u,t,ptr s.stack,i,z.1,z.2.1,z.2.2],i ≤ n+m,132*(n+m-i)+5,
      [Assn.list b (column dst),Assn.list h (heads s.todo),
       Assn.list l (List.ofFn (build src m).links),Assn.list u (List.ofFn s.prev),
       Assn.list t (List.ofFn s.time)]⟩) with ⟨x₀,p₀,y₀⟩
  · have v := valid src dst r i
    have hh : (heads (walk src dst r i).todo).length = n := List.length_ofFn
    have hu : (List.ofFn (walk src dst r i).prev).length = n := List.length_ofFn
    have ht : (List.ofFn (walk src dst r i).time).length = n := List.length_ofFn
    have ht' : walk src dst r (i+1) = step dst i (walk src dst r i) := rfl
    sep_step
    · obtain ⟨a,xs,hs,hx⟩ := stack_exists (xs := (walk src dst r i).stack) (by omega)
      have ha := edge_at (s := walk src dst r i) hx
      iterate 3 sep_step
      · subst p x
        obtain ⟨e,es,he,hp⟩ := stack_exists (xs := (walk src dst r i).todo a) (by omega)
        have hj := congrArg (· - 1) (ha.trans hp)
        rw [Nat.add_sub_cancel] at hj
        have hnext := edge_next src dst r v hx he hj
        have hy : (column dst)[(heads (walk src dst r i).todo)[ptr (walk src dst r i).stack-1]'(by omega)-1]'(by omega) = (dst e).val := by
          simp only [hj,column_get]
        have hseen : (List.ofFn (walk src dst r i).time)[(column dst)[(heads
            (walk src dst r i).todo)[ptr (walk src dst r i).stack-1]'(by omega)-1]'(by omega)]'(by omega) =
            (walk src dst r i).time (dst e) := by simp only [hy,List.getElem_ofFn,Fin.eta]
        iterate 3 sep_step
        · subst y
          have hz : (walk src dst r i).time (dst e) = 0 := by omega
          have hs' := write (walk src dst r i).prev (dst e) (ptr (walk src dst r i).stack)
          have ht'' := write (walk src dst r i).time (dst e) (i+2)
          sep_run
          all_goals
            simp only [hy,hs',ht'',hnext]
            simp only [ht',step,hs,he,hz,ite_true,openAt,consume,ptr]
        · subst y
          have hz : (walk src dst r i).time (dst e) ≠ 0 := by omega
          sep_run
          all_goals
            try rw [hnext]
            simp only [ht',step,hs,he,ite_eq_right hz,consume]
      · subst p x
        have he := ptr_zero (xs := (walk src dst r i).todo a) (by omega)
        have hv' := prev_at src dst r v hx hs
        sep_run
        all_goals
          try rw [hv']
          simp only [ht',step,hs,he]
    · have hs := ptr_zero (xs := (walk src dst r i).stack) (by omega)
      have hi' : walk src dst r (i+1) = walk src dst r i := by rw [ht',step,hs]
      sep_run
      all_goals rw [hi']
  · sep_run
  exact htop

end GraphicMI.Ram.Flood
