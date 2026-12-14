module

public import GraphicMI.Ram.CentroidChain

/-! The three constant-time operations of linked DFS. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs

open LGraph TreeCuts Search Median EntryScan WordRAM WordRAM.Sep WordRAM.Std

wram_def follow (nxt,a,j,x) {
  b := mem[nxt+j]
  if b { return b }
  return mem[a+x]
}

wram_def prepend (fst,a,y,q) {
  mem[a+y] := q
  b := mem[fst+y]
  if b { return b }
  return q
}

wram_def eligible (key,seen,p,y) {
  if mem[key+y] == p {
    if mem[seen+y] { return 0 }
    return 1
  }
  return 0
}

variable {n m k : ℕ} (D : Darts n m k) (a : Counts n) (key : Fin n → Fin n)
  (p : Fin n) (s : Search.State (Fin n)) (v : Counts n)

def followSpec : Spec (Fin k) where
  pre j args := ⨆ (nxt : ℕ) (b : ℕ),
    ⌜args = [nxt,b,j.val,(D.src j).val]⌝ *
    Assn.list nxt (List.ofFn D.next) * Assn.list b (List.ofFn a)
  post j args ret := ⨆ (nxt : ℕ) (b : ℕ),
    ⌜args = [nxt,b,j.val,(D.src j).val] ∧ ret = resume D a j⌝ *
    Assn.list nxt (List.ofFn D.next) * Assn.list b (List.ofFn a)

def prependSpec : Spec (Fin n × ℕ) where
  pre := fun (y,q) args => ⨆ (fst : ℕ) (b : ℕ),
    ⌜args = [fst,b,y.val,q]⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list b (List.ofFn a)
  post := fun (y,q) args ret => ⨆ (fst : ℕ) (b : ℕ),
    ⌜args = [fst,b,y.val,q] ∧ ret = head D y q⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list b (List.ofFn (Function.update a y q))

def region (x : Fin n) := decide (key x = p)

def flags (x : Fin n) := if s.seen x then 1 else v x

def testSpec : Spec (Fin n) where
  pre y args := ⨆ (g : ℕ) (b : ℕ),
    ⌜args = [g,b,p.val,y.val]⌝ *
    Assn.list g (names key) * Assn.list b (List.ofFn (flags s v))
  post y args ret := ⨆ (g : ℕ) (b : ℕ),
    ⌜args = [g,b,p.val,y.val] ∧ ret = if fresh (region key p) s y then 1 else 0⌝ *
    Assn.list g (names key) * Assn.list b (List.ofFn (flags s v))

variable {P : Program} {w f : ℕ}

theorem follow_meets (hp : P.procs[f]? = some follow) :
    Meets w P f ((followSpec D a).withCost fun _ _ => 26) := by
  have hn : (List.ofFn D.next).length = k := List.length_ofFn
  have ha : (List.ofFn a).length = n := List.length_ofFn
  sep_enter j
  have hj := j.isLt
  have hx := (D.src j).isLt
  sep_step
  simp only [List.getElem_ofFn,Fin.eta] at hb_1
  subst b_1
  sep_run <;> simp_all [resume]

theorem prepend_meets (hp : P.procs[f]? = some prepend) :
    Meets w P f ((prependSpec D a).withCost fun _ _ => 26) := by
  have hn : (List.ofFn D.first).length = n := List.length_ofFn
  have ha : (List.ofFn a).length = n := List.length_ofFn
  sep_enter ⟨y,q⟩
  have hy := y.isLt
  iterate 2 sep_step
  simp only [List.getElem_ofFn,Fin.eta] at hb_1
  subst b_1
  sep_run <;> first | exact set_word _ _ _ | simp_all [head]

theorem test_meets (hw : 1 < 2^w) (hz : ∀ x, key x = p → v x = 0)
    (hp : P.procs[f]? = some eligible) :
    Meets w P f ((testSpec key p s v).withCost fun _ _ => 26) := by
  have hn := names_length key
  have ha : (List.ofFn (flags s v)).length = n := List.length_ofFn
  sep_enter y
  have hy := y.isLt
  sep_step
  · have he : key y = p := Fin.ext (by simpa [names] using hcond)
    sep_run <;> simp_all [flags,fresh,region]
  · have he : key y ≠ p := by simpa [names,← Fin.ext_iff] using hcond
    sep_run
    simp [fresh,region,he]

end GraphicMI.Ram.CentroidRoots.Dfs
