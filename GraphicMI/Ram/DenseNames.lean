module

public import GraphicMI.Ram.DenseData

/-!
# Recovering original vertex identifiers

The first pass scatters names using the compact indices. Every occurrence
of an endpoint writes the same value to its slot. The next pass emits one
original name for each marked index in increasing order of compact index.
-/

@[expose] public section

namespace GraphicMI.Ram.Density
open WordRAM WordRAM.Sep WordRAM.Std

variable {n l : ℕ} (pos : Fin l → Fin n) (name : Fin n → ℕ)

def table (i : ℕ) := List.ofFn fun j => if j ∈ (earlier i).image pos then name j else 0

@[simp] theorem table_length (i : ℕ) : (table pos name i).length = n := List.length_ofFn

@[simp] theorem table_zero : table pos name 0 = List.replicate n 0 := by
  simp [table,List.ofFn_const]

theorem table_full (h : Function.Surjective pos) : table pos name l = List.ofFn name := by
  have he : Finset.univ.image pos = Finset.univ := by
    ext j
    simp [h j]
  simp [table,he]

theorem table_set (i : ℕ) (hi : i < l) :
    (table pos name i).set (pos ⟨i,hi⟩).val (name (pos ⟨i,hi⟩)) = table pos name (i+1) := by
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have hj' : j < n := by simpa using hj
  simp only [List.getElem_set,table,List.getElem_ofFn,earlier_succ ⟨i,hi⟩,Finset.image_insert,
    Finset.mem_insert]
  by_cases he : (pos ⟨i,hi⟩).val = j
  · subst j
    simp
  · have hne : (⟨j,hj'⟩ : Fin n) ≠ pos ⟨i,hi⟩ := fun h => he (congrArg Fin.val h.symm)
    simp [he,hne]

wram_def recover (l, idx, orig, out) {
  for i in 0 .. l {
    mem[out + mem[idx+i]] := mem[orig+i]
  }
  return 0
}

def recoverSpec : Spec Unit where
  pre _ args := ⨆ (idx : ℕ) (orig : ℕ) (out : ℕ),
    ⌜args = [l,idx,orig,out]⌝ *
    Assn.list idx (List.ofFn fun i => (pos i).val) * Assn.list orig (List.ofFn (name ∘ pos)) *
    Assn.list out (List.replicate n 0)
  post _ args r := ⨆ (idx : ℕ) (orig : ℕ) (out : ℕ),
    ⌜args = [l,idx,orig,out] ∧ r = 0⌝ *
    Assn.list idx (List.ofFn fun i => (pos i).val) * Assn.list out (List.ofFn name)

theorem recover_meets (h : Function.Surjective pos) {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2^w) (hp : p.procs[f]? = some recover) :
    Meets w p f ((recoverSpec pos name).withCost fun _ _ => 36*l+16) := by
  have hx : (List.ofFn fun i => (pos i).val).length = l := List.length_ofFn
  have hy : (List.ofFn (name ∘ pos)).length = l := List.length_ofFn
  sep_enter
  sep_for fun i => ⟨[l,idx,orig,out,i], i ≤ l, 25*(l-i)+4,
    [Assn.list idx (List.ofFn fun i => (pos i).val), Assn.list orig (List.ofFn (name ∘ pos)),
      Assn.list out (table pos name i)]⟩
  · have hu := table_length pos name i
    have hi : (List.ofFn fun i => (pos i).val)[i]'(by omega) < n := by simp
    sep_run
    simpa using table_set pos name i hhi
  · sep_run
    exact table_full pos name h

variable (S : Finset (Fin n))

def emitted := List.ofFn fun i => name (Restrict.index S i)

@[simp] theorem emitted_length : (emitted name S).length = S.card := List.length_ofFn

wram_def emit (n, dict, mask, out) {
  j := 0
  for i in 0 .. n {
    if mem[mask+i] == 1 {
      mem[out+j] := mem[dict+i]
      j := j+1
    }
  }
  return j
}

def emitSpec : Spec (List ℕ) where
  pre xs args := ⨆ (dict : ℕ) (mask : ℕ) (out : ℕ),
    ⌜args = [n,dict,mask,out] ∧ xs.length = n⌝ *
    Assn.list dict (List.ofFn name) * Assn.list mask (Restrict.bitmap S) * Assn.list out xs
  post _ args j := ⨆ (dict : ℕ) (mask : ℕ) (out : ℕ),
    ⌜args = [n,dict,mask,out] ∧ j = S.card⌝ * Assn.list out (emitted name S)

theorem emit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some emit) :
    Meets w p f ((emitSpec name S).withCost fun _ _ => 50*n+20) := by
  have hx : (List.ofFn name).length = n := List.length_ofFn
  have hy := Restrict.bitmap_length S
  sep_enter xs
  sep_step
  sep_for fun i => ⟨[n,dict,mask,out,Restrict.size S i,i], i ≤ n, 39*(n-i)+5,
    [Assn.list dict (List.ofFn name),Assn.list mask (Restrict.bitmap S),
      Assn.list out (Restrict.buf S name xs i)]⟩
  · have hu := Restrict.buf_length S name xs h i hhi.le
    have hk := Restrict.size_le S i
    sep_step
    · have he := (Restrict.bit S i hhi).mp hcond
      have hsz : Restrict.size S (i+1) = Restrict.size S i + 1 := by
        simp [Restrict.size,Restrict.kept_succ S i hhi,he]
      sep_run
      simpa using Restrict.buf_write S name xs h i hhi he
    · have he := mt (Restrict.bit S i hhi).mpr hcond
      have hsz : Restrict.size S (i+1) = Restrict.size S i := by
        simp [Restrict.size,Restrict.kept_succ S i hhi,he]
      sep_run
      simp [Restrict.buf,Restrict.kept_succ S i hhi,he,hsz]
  · have he : Assn.list out (Restrict.buf S name xs n) =
        Assn.list out (emitted name S) * Assn.list (out+S.card) (xs.drop S.card) := by
      rw [Restrict.buf_full,Assn.list_append,List.length_ofFn]
      rfl
    sep_apply he
    sep_run

end GraphicMI.Ram.Density
