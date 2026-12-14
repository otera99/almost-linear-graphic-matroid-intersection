module

public import GraphicMI.Ram.CentroidRoots
public import GraphicMI.Ram.Compact
public import GraphicMI.CentroidSelector
import Mathlib.Tactic.Ring

/-!
# Starting forests and reusable component indices

A vertex in a compact loopless instance is incident to every spanning
forest. Thus its dense input index already serves as its global table
index at all times. A single representative column from the initial
forest works for all subsequent forest states.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open WordRAM LGraph TreeCuts Search.Indexed

variable {n m : ℕ} {G : LGraph (Fin n) (Fin m)} {S : ℕ → ℕ} {T : Finset (Fin m)}

def Tight (G : LGraph (Fin n) (Fin m)) := ∀ x, ∃ i, G.Incident x i

theorem tight {V E : Type*} (G : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ) :
    Tight (Compact.graph G f name) := by
  let key := Compact.values G f name
  intro x
  obtain ⟨p,hp⟩ := (Compact.enumeration key).surjective x
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp p.property
  have hs : Compact.slot key i = x := by
    unfold Compact.slot
    exact (congrArg (Compact.enumeration key) (Subtype.ext hi)).trans hp
  cases i using Fin.addCases with
  | left j => exact ⟨j,.inl hs⟩
  | right j => exact ⟨j,.inr hs⟩

theorem support (ht : Tight G) (hl : G.Loopless) (P : TreeCuts G T) :
    endpoints G T = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨i,hi⟩ := ht x
  have h := (G.spans_iff T i).mp (P.tree.2 i)
  have hx : ∃ e, e ∈ T ∧ G.Incident x e := by
    rcases hi with rfl | rfl
    · obtain ⟨e,he,ha⟩ := P.first_edge h (hl i)
      exact ⟨e,(P.mem_path.mp he).1,ha⟩
    · obtain ⟨e,he,ha⟩ := P.first_edge h.symm (Ne.symm (hl i))
      exact ⟨e,(P.mem_path.mp he).1,ha⟩
  obtain ⟨e,he,hes⟩ := hx
  exact Finset.mem_union.mpr (hes.imp (fun h => Finset.mem_image.mpr ⟨e,he,h⟩)
    (fun h => Finset.mem_image.mpr ⟨e,he,h⟩))

theorem direct (ht : Tight G) (hl : G.Loopless) (P : TreeCuts G T) :
    Numbering some (endpoints G T) := by
  rw [support ht hl P]
  exact ⟨by simp,fun h h' => Option.some.inj (h.trans h'.symm)⟩

theorem connected (hT : G.SpanningForest T) (x y : Fin n) :
    G.Joined (earlier m) x y ↔ G.Joined T x y := by
  rw [earlier_all, G.joined_iff, G.joined_iff]
  exact ⟨fun h c hc => h c fun i _ => hT.2 i c hc,
    fun h c hc => h c fun i _ => hc i (Finset.mem_univ _)⟩

def root (z : Vector ℕ n) (x : Fin n) : Fin n :=
  if h : z[x.val] < n then ⟨_,h⟩ else x

def table (n : ℕ) (S : ℕ → ℕ) : Vector ℕ n := Vector.ofFn fun i => S i.val

theorem table_out (n : ℕ) (S : ℕ → ℕ) : (table n S).toList = column n S := by
  exact Vector.toList_ofFn

theorem Valid.lookup (h : Valid G S) (x : Fin n) : (root (table n S) x).val = S x := by
  simp [root,table,h.lt _ x.isLt]

theorem Valid.fixed (h : Valid G S) (x : Fin n) :
    root (table n S) (root (table n S) x) = root (table n S) x := by
  apply Fin.ext
  rw [h.lookup,h.lookup,h.idem _ x.isLt]

/-- Reuse this key even after changing the current forest. -/
theorem Valid.components (h : Valid G S) (P : TreeCuts G T) (x y : Fin n) :
    root (table n S) y = root (table n S) x ↔ y ∈ P.component x := by
  rw [eq_comm, ← Fin.val_inj, h.lookup,h.lookup,h.same,connected P.tree,mem_component]

def treeLabels (f : Vector ℕ m) :=
  (List.finRange m).filter fun i => decide (f[i.val] = 1)

noncomputable def mask (G : LGraph (Fin n) (Fin m)) : Vector ℕ m :=
  Vector.ofFn fun e => if e ∈ selected G m then 1 else 0

theorem mask_out (G : LGraph (Fin n) (Fin m)) : (mask G).toList = flags G := by
  exact Vector.toList_ofFn

theorem treeLabels_mem (G : LGraph (Fin n) (Fin m)) (e : Fin m) :
    e ∈ treeLabels (mask G) ↔ e ∈ selected G m := by
  simp only [treeLabels, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  rw [mask, Vector.getElem_ofFn]
  simp

theorem treeLabels_length (f : Vector ℕ m) : (treeLabels f).length ≤ m :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

theorem output_tables (G : LGraph (Fin n) (Fin m)) (S : ℕ → ℕ) :
    output G ++ column n S =
      [(selected G m).card,m] ++ srcCells G ++ dstCells G ++ (mask G).toList ++ (table n S).toList := by
  rw [output, mask_out,table_out]

theorem cost_le (hn : n ≤ 2*m) : cost n m + 2 ≤
    90*m * Nat.log 2 (2*m) + 376*m + 162 := by
  have h₁ := Nat.log_mono_right (b := 2) hn
  have h₂ := Nat.mul_le_mul hn h₁
  have h₃ := Nat.mul_le_mul_left m h₁
  unfold cost scanCost dumpCost WordRAM.Std.ufFindCost
  nlinarith

/-- Two verified executions whose intermediate words coincide exactly.
The size bound is independent of the number of isolated original vertices. -/
theorem compact_start {V E : Type*} (G : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ)
    (h : Compact.Faithful G f name) (hl : ∀ e, G.src (f e) ≠ G.dst (f e)) (ω : ℕ → Bool) :
    let xs := Compact.input (Compact.values G f name)
    ∃ n ≤ 2*m, ∃ (H : LGraph (Fin n) (Fin m)) (v : Fin n ↪ V) (S : ℕ → ℕ) (t u : ℕ),
      Presents G H v f ∧ Tight H ∧ H.Loopless ∧ Valid H S ∧ H.SpanningForest (selected H m) ∧
      RunsTo (wordSize 2 xs) Compact.prog xs ω (encode H) t ∧
      RunsTo (wordSize 2 (encode H)) prog (encode H) ω (output H ++ column n S) u ∧
      t ≤ Compact.bound m ∧ u ≤ 90*m * Nat.log 2 (2*m) + 376*m + 162 := by
  let H := Compact.graph G f name
  obtain ⟨v,hv⟩ := Compact.presents G f name h
  obtain ⟨t,hr,ht⟩ := Compact.runs (Compact.values G f name) (c := 2) le_rfl ω
  rw [Compact.result,Compact.compacted_graph,← List.append_assoc] at hr
  obtain ⟨S,u,hS,hu,hc⟩ := runs H (c := 2) le_rfl ω
  have hn := (Compact.card_le (Compact.values G f name)).trans_eq (two_mul m).symm
  refine ⟨_,hn,H,v,S,t,u,hv,tight G f name,?_,hS,selected_spanning H,hr,hu,ht,hc.trans (cost_le hn)⟩
  intro e he
  exact hl e ((hv.src e).symm.trans ((congrArg v he).trans (hv.dst e)))

end GraphicMI.Ram.CentroidRoots
