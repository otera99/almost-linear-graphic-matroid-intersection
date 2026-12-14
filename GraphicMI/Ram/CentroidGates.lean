module

public import GraphicMI.Ram.CentroidPrefix

/-! One RAM pass over sparse positions generates the exits and parents
of all gates in exactly the prefix order. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.GateScan

open WordRAM WordRAM.Sep WordRAM.Std Prefix

wram_def pack (n,edge,parent,outId,gateId,ex,up) {
  k := 0
  for i in 0 .. n {
    e := mem[edge+i]
    if e {
      mem[ex+k] := mem[outId+(e-1)]
      mem[up+k] := mem[gateId+mem[parent+i]]
      k := k+1
    }
  }
  return k
}

variable {n m : ℕ} (a : Fin n → ℕ)

def buf (g : Fin n → ℕ) (xs : List ℕ) (i : ℕ) :=
  (kept a i).map g ++ xs.drop (count a i)

@[simp] theorem buf_zero (g : Fin n → ℕ) (xs : List ℕ) : buf a g xs 0 = xs := by
  simp [buf,kept]

theorem buf_write (g : Fin n → ℕ) (xs : List ℕ) (hx : xs.length = count a n)
    (i : ℕ) (hi : i < n) (he : a ⟨i,hi⟩ ≠ 0) :
    (buf a g xs i).set (count a i) (g ⟨i,hi⟩) = buf a g xs (i+1) := by
  have hlt : count a i < xs.length := hx.symm ▸ (at_hit a he).choose
  unfold buf
  rw [List.set_append_right _ _ (by simp [count]), List.length_map,
    show count a i - (kept a i).length = 0 from Nat.sub_self _,
    List.drop_eq_getElem_cons hlt, List.set_cons_zero, count_hit a i hi he,
    kept_succ a i hi, ite_eq_right he,List.map_append, List.append_assoc]
  rfl

theorem buf_length (g : Fin n → ℕ) (xs : List ℕ) (hx : xs.length = count a n)
    (i : ℕ) (hi : i < n) (he : a ⟨i,hi⟩ ≠ 0) :
    count a i < (buf a g xs i).length := by
  have hlt : count a i < count a n := (at_hit a he).choose
  rw [buf,List.length_append,List.length_map,List.length_drop,hx]
  unfold count at *
  omega

theorem buf_full (g : Fin n → ℕ) (xs : List ℕ) (hx : xs.length = count a n) :
    buf a g xs n = (kept a n).map g := by simp [buf,← hx]

variable (pa : Fin n → ℕ) (outId : Fin m → ℕ) (gateId : Fin n → ℕ)

def lookup (f : Fin m → ℕ) (i : ℕ) := if h : i < m then f ⟨i,h⟩ else 0
def outVal (i : Fin n) := lookup outId (a i - 1)
def upVal (i : Fin n) := lookup gateId (pa i)

def spec : Spec (List ℕ × List ℕ) where
  pre := fun (xs,ys) args =>
    ⨆ (edge : ℕ) (parent : ℕ) (u : ℕ) (v : ℕ) (ex : ℕ) (up : ℕ),
    ⌜args = [n,edge,parent,u,v,ex,up] ∧ xs.length = count a n ∧ ys.length = count a n⌝ *
    Assn.list edge (List.ofFn a) * Assn.list parent (List.ofFn pa) *
    Assn.list u (List.ofFn outId) * Assn.list v (List.ofFn gateId) *
    Assn.list ex xs * Assn.list up ys
  post := fun _ args k =>
    ⨆ (edge : ℕ) (parent : ℕ) (u : ℕ) (v : ℕ) (ex : ℕ) (up : ℕ),
    ⌜args = [n,edge,parent,u,v,ex,up] ∧ k = count a n⌝ *
    Assn.list edge (List.ofFn a) * Assn.list parent (List.ofFn pa) *
    Assn.list u (List.ofFn outId) * Assn.list v (List.ofFn gateId) *
    Assn.list ex ((kept a n).map (outVal a outId)) *
    Assn.list up ((kept a n).map (upVal pa gateId))

set_option maxHeartbeats 1200000 in
theorem pack_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : n < 2^w)
    (he : ∀ i, a i ≤ m) (hp : ∀ i, pa i < n)
    (hcode : p.procs[f]? = some pack) :
    Meets w p f ((spec a pa outId gateId).withCost fun _ _ => 80*n+20) := by
  have h₁ : (List.ofFn a).length = n := List.length_ofFn
  have h₂ : (List.ofFn pa).length = n := List.length_ofFn
  have h₃ : (List.ofFn outId).length = m := List.length_ofFn
  have h₄ : (List.ofFn gateId).length = n := List.length_ofFn
  sep_enter ⟨xs,ys⟩
  sep_step
  sep_for (fun i (e : ℕ) => ⟨[n,edge,parent,u,v,ex,up,count a i,i,e],i ≤ n,65*(n-i)+6,
    [Assn.list edge (List.ofFn a), Assn.list parent (List.ofFn pa),
     Assn.list u (List.ofFn outId), Assn.list v (List.ofFn gateId),
     Assn.list ex (buf a (outVal a outId) xs i), Assn.list up (buf a (upVal pa gateId) ys i)]⟩) with e
  · have hc := count_le a i
    iterate 2 sep_step
    · have hrw : e_1 = a ⟨i,hhi⟩ := by simpa using he_1
      have hh : a ⟨i,hhi⟩ ≠ 0 := by rwa [← hrw]
      have hl := buf_length a (outVal a outId) xs h i hhi hh
      have hr := buf_length a (upVal pa gateId) ys h_1 i hhi hh
      have hm := he ⟨i,hhi⟩
      have hi := hp ⟨i,hhi⟩
      have hj := count_hit a i hhi hh
      have hi' : (List.ofFn pa)[i] < n := by simpa using hi
      sep_run
      · simpa [outVal,lookup,hrw,show a ⟨i,hhi⟩ - 1 < m by omega] using
          buf_write a (outVal a outId) xs h i hhi hh
      · simpa [upVal,lookup,hi] using buf_write a (upVal pa gateId) ys h_1 i hhi hh
    · have hrw : e_1 = a ⟨i,hhi⟩ := by simpa using he_1
      have hh : a ⟨i,hhi⟩ = 0 := by rwa [← hrw]
      have hj := count_skip a i hhi hh
      sep_run <;> simp [buf,kept_succ a i hhi,hh,hj]
  · sep_run
    · exact buf_full _ _ _ h
    · exact buf_full _ _ _ h_1

end GraphicMI.Ram.CentroidRoots.GateScan
