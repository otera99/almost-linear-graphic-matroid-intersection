module

public import GraphicMI.Ram.EulerLists
public import WordRAM.Std.Array

/-! A backward scan initializes the stacks, including both darts of every odd loop. -/

@[expose] public section
namespace GraphicMI.Ram.Euler
open WordRAM WordRAM.Sep MaxFlow.Euler MaxFlow.Euler.Indexed

variable {V A : Type*} [DecidableEq V] {n m w : ℕ}
  (ev : V ≃ Fin n) (ea : A ≃ Fin m) (tail head : A → V) (g : A → ℕ)

def endpoints (f : A → V) := table ea (fun a => (ev (f a)).val)

omit [DecidableEq V] in
@[simp] theorem endpoints_length (f : A → V) : (endpoints ev ea f).length = m := table_length _ _

def suffix (i : ℕ) := (indices ea).drop (m-i)

theorem suffix_step (i : ℕ) (hi : i < m) :
    suffix ea (i+1) = ea.symm ⟨m-1-i,by omega⟩ :: suffix ea i := by
  unfold suffix
  have hh : m-(i+1) < (indices ea).length := by rw [length_indices]; omega
  rw [List.drop_eq_getElem_cons hh,show m-(i+1)+1=m-i by omega]
  simp [indices,show m-(i+1)=m-1-i by omega]

@[simp] theorem suffix_nil : suffix ea 0 = [] := by simp [suffix,length_indices]
@[simp] theorem suffix_all : suffix ea m = indices ea := by simp [suffix]

def stack (i : ℕ) := heads ev ea (incidence tail head g (suffix ea i))
def next (s : List ℕ) (i : ℕ) := links ea tail head g s (suffix ea i)

@[simp] theorem stack_len (i : ℕ) : (stack ev ea tail head g i).length = n := heads_length _ _ _
@[simp] theorem next_len (s : List ℕ) (i : ℕ) : (next ea tail head g s i).length = s.length :=
  links_length _ _ _ _ _ _

theorem stack_start : stack ev ea tail head g 0 = List.replicate n 0 := by
  rw [stack,suffix_nil,incidence]
  exact table_const ev 0

theorem next_start (s : List ℕ) : next ea tail head g s 0 = s := by rw [next,suffix_nil,links]

theorem heads_push (adj : V → List (A × Bool)) (d : A × Bool) :
    (heads ev ea adj).set (ev (src tail head d)).val (slot ea d + 1) =
      heads ev ea (push tail head adj d) :=
  heads_set ev ea adj _ (d :: _)

theorem even_step (s : List ℕ) {i : ℕ} (hi : i < m)
    (he : (table ea g)[m-1-i]'(by simp; omega) % 2 = 0) :
    stack ev ea tail head g i = stack ev ea tail head g (i+1) ∧
      next ea tail head g s i = next ea tail head g s (i+1) := by
  simp only [table,List.getElem_ofFn] at he
  simp [stack,next,suffix_step ea i hi,incidence,links,he]

theorem odd_step (s : List ℕ) {i : ℕ} (hi : i < m)
    (he : (table ea g)[m-1-i]'(by simp; omega) % 2 ≠ 0) :
    let j := m-1-i
    let x := (endpoints ev ea tail)[j]'(by simp [j]; omega)
    let y := (endpoints ev ea head)[j]'(by simp [j]; omega)
    let p := stack ev ea tail head g i
    let q := p.set x (2*j+1)
    let z := next ea tail head g s i
    x < n ∧ y < n ∧ q.set y (2*j+2) = stack ev ea tail head g (i+1) ∧
      (z.set (2*j) (p[x]'(by simp [p,x,endpoints,table]))).set (2*j+1) (q[y]'(by
        simp [q,p,y,endpoints,table])) = next ea tail head g s (i+1) := by
  let a := ea.symm ⟨m-1-i,by omega⟩
  let adj := incidence tail head g (suffix ea i)
  have hodd : g a % 2 = 1 := by simp only [table,List.getElem_ofFn] at he; unfold a; omega
  have hp : (heads ev ea adj).set (ev (tail a)).val (2*(m-1-i)+1) =
      heads ev ea (push tail head adj (a,false)) := by
    simpa [src,slot,a] using heads_push ev ea tail head adj (a,false)
  have hq : (heads ev ea (push tail head adj (a,false))).set (ev (head a)).val (2*(m-1-i)+2) =
      heads ev ea (push tail head (push tail head adj (a,false)) (a,true)) := by
    simpa [src,slot,a,Nat.add_assoc] using
      heads_push ev ea tail head (push tail head adj (a,false)) (a,true)
  dsimp only
  simp only [endpoints,table,List.getElem_ofFn]
  refine ⟨(ev (tail a)).isLt,(ev (head a)).isLt,?_,?_⟩
  · unfold stack
    rw [suffix_step ea i hi,incidence,ite_eq_left hodd]
    exact (congrArg (fun l : List ℕ => l.set (ev (head a)).val (2*(m-1-i)+2)) hp).trans hq
  · unfold next stack
    rw [suffix_step ea i hi,links,ite_eq_left hodd]
    unfold a adj at hp
    simp only [hp,heads_get,slot,Equiv.apply_symm_apply,Bool.toNat_false,Bool.toNat_true,add_zero]

wram_def prepare (m,src,dst,flow,hs,ln) {
  for i in 0 .. m {
    j := m-1-i
    if mem[flow+j] % 2 {
      x := mem[src+j]
      y := mem[dst+j]
      mem[ln+(2*j)] := mem[hs+x]
      mem[hs+x] := 2*j+1
      mem[ln+(2*j+1)] := mem[hs+y]
      mem[hs+y] := 2*j+2
    }
  }
  return 0
}

def prepareSpec : Spec (List ℕ) where
  pre s args := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (hs : ℕ) (ln : ℕ),
    ⌜args = [m,src,dst,flow,hs,ln] ∧ s.length = 2*m⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list flow (table ea g) * Assn.list hs (List.replicate n 0) * Assn.list ln s
  post s args r := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (hs : ℕ) (ln : ℕ),
    ⌜args = [m,src,dst,flow,hs,ln] ∧ r=0⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list flow (table ea g) * Assn.list hs (stack ev ea tail head g m) *
      Assn.list ln (next ea tail head g s m)

set_option maxHeartbeats 1600000 in
theorem prepare_meets {p : Program} {f : ℕ} (hp : p.procs[f]? = some prepare)
    (hw : 2 < 2^w) (hm : 2*m < 2^w) :
    Meets w p f ((prepareSpec ev ea tail head g).withCost fun _ _ => 100*m+25) := by
  have hsrc := endpoints_length ev ea tail
  have hdst := endpoints_length ev ea head
  have hflow := table_length ea g
  sep_enter s
  sep_for (fun i (u : ℕ × ℕ × ℕ) =>
    ⟨[m,src,dst,flow,hs,ln,i,u.1,u.2.1,u.2.2],i ≤ m,90*(m-i)+4,
      [Assn.list src (endpoints ev ea tail),Assn.list dst (endpoints ev ea head),
       Assn.list flow (table ea g),Assn.list hs (stack ev ea tail head g i),
       Assn.list ln (next ea tail head g s i)]⟩) with ⟨j₀,x₀,y₀⟩
  · have hh := stack_len ev ea tail head g i
    have hl := next_len ea tail head g s i
    iterate 2 sep_step
    · subst j
      have hh' := odd_step ev ea tail head g s hhi (by omega)
      obtain ⟨hx,hy,h1,h2⟩ := hh'
      sep_run
    · subst j
      obtain ⟨h1,h2⟩ := even_step ev ea tail head g s hhi (by omega)
      sep_run
  · sep_run
  all_goals first | exact (stack_start ev ea tail head g).symm |
    exact (next_start ea tail head g s).symm

end GraphicMI.Ram.Euler
