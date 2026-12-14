module

public import GraphicMI.Ram.CentroidLayer

/-!
# All levels from the two output columns

The program uses only the compact endpoints, the current forest mask and
the reusable representative array. The region seed comes directly from
the local bucket built at that layer. No choice of a finite enumeration
appears in the program.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search Search.Indexed

variable {n m N : ℕ} (G : LGraph (Fin n) (Fin m)) (z : Vector ℕ n) (f : Vector ℕ m)
  (adj : Fin n → List (Fin n)) (inc : Fin n → List (Fin n × Fin m))

structure Frame (n m N : ℕ) where
  rows : Rows (Fin n) (Fin m) n N
  key : Fin n → Fin n

def buildRows (N : ℕ) : ℕ → Frame n m N
  | 0 => ⟨Vector.replicate _ (Vector.replicate _ none),root z⟩
  | j+1 =>
    let t := buildRows N j
    if h : j < 1 + Nat.clog 2 (2*N) then
      let a := level some adj inc (blocks t.key adj)
      ⟨t.rows.set j a, Assembly.rowKey G some a⟩
    else t

def assemble (N : ℕ) :=
  let es := treeLabels f
  let a := get some [] (adjacency some G es)
  let l := get some [] (labelled some G es)
  (buildRows G z a l N (1 + Nat.clog 2 (2*N))).rows

variable {G z f adj inc} {T : Finset (Fin m)} {S : ℕ → ℕ}
  {P : TreeCuts G T} {s : Selector G T}

def Lists (f : Vector ℕ m) (T : Finset (Fin m)) := ∀ e, e ∈ treeLabels f ↔ e ∈ T

def chooseOrder (G : LGraph (Fin n) (Fin m)) (h : Lists f T) : Selector G T :=
  Selector.byLists (treeLabels f) h localList local_mem

theorem labelled_ok (hf : Lists f T) (G : LGraph (Fin n) (Fin m)) :
    Labelled G T (get some [] (labelled some G (treeLabels f))) := by
  intro y x i
  rw [labelled_spec some global _ (by simp),hf]

theorem neighbors (G : LGraph (Fin n) (Fin m)) (f : Vector ℕ m) :
    get some [] (adjacency some G (treeLabels f)) = build G (treeLabels f) :=
  adjacency_eq some global _ (by simp)

structure Prefix (P : TreeCuts G T) (s : Selector G T) (j : ℕ) (t : Frame n m N) : Prop where
  rows : ∀ i : Level N, i.val < j → AccurateAt P s i.val t.rows[i.val]
  classes : Classes ((s.hierarchy P).block j) t.key

theorem Valid.prefix (h : Valid G S) (P : TreeCuts G T) (hs : ByHead s)
    (hi : Labelled G T inc) {j : ℕ} (hj : j ≤ 1 + Nat.clog 2 (2*N)) :
    Prefix P s j (buildRows G (table n S) s.adj inc N j) := by
  induction j with
  | zero => exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,h.classes P⟩
  | succ j ih =>
    have hlt := Nat.lt_of_succ_le hj
    have hv := ih (Nat.le_of_lt hlt)
    have hc := hv.classes.layer hs hi
    rw [buildRows,dite_eq_left hlt]
    refine ⟨?_,hc.next⟩
    intro i hi
    dsimp only
    by_cases he : j = i.val
    · subst j
      rw [Vector.getElem_set_self]
      exact hc
    rw [Vector.getElem_set_ne hlt i.isLt he]
    exact hv.rows i (by omega)

theorem Valid.assemble (h : Valid G S) (P : TreeCuts G T) (hf : Lists f T) (i : Level N) :
    AccurateAt P (chooseOrder G hf) i.val
      (CentroidRoots.assemble G (table n S) f N)[i.val] := by
  dsimp only [CentroidRoots.assemble]
  rw [neighbors]
  exact (h.prefix P (s := chooseOrder G hf) (fun _ _ => rfl)
    (labelled_ok hf G) (N := N) le_rfl).rows i i.isLt

/-- The first forest uses precisely the two columns computed by the
word program. All later masks can reuse its root column. -/
theorem from_output (G : LGraph (Fin n) (Fin m)) (N : ℕ) (ω : ℕ → Bool) :
    ∃ S t, Valid G S ∧
      WordRAM.RunsTo (WordRAM.wordSize 2 (encode G)) prog (encode G) ω
        ([(selected G m).card,m] ++ srcCells G ++ dstCells G ++
          (mask G).toList ++ (table n S).toList) t ∧
      t ≤ cost n m + 2 ∧
      (∀ i : Level N, AccurateAt (G.treeCuts (selected_spanning G))
        (chooseOrder G (show Lists (mask G) (selected G m) from treeLabels_mem G)) i.val
        (assemble G (table n S) (mask G) N)[i.val]) ∧
      ∀ (T : Finset (Fin m)) (P : TreeCuts G T) (f : Vector ℕ m) (hf : Lists f T)
        (i : Level N), AccurateAt P (chooseOrder G hf) i.val (assemble G (table n S) f N)[i.val] := by
  obtain ⟨S,t,hs,hr,ht⟩ := runs G (c := 2) le_rfl ω
  rw [output_tables] at hr
  exact ⟨S,t,hs,hr,ht,fun i => hs.assemble _ _ i,fun _ P _ hf i => hs.assemble P hf i⟩

end GraphicMI.Ram.CentroidRoots
