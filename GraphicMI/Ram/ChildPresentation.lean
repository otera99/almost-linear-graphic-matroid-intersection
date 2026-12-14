module

public import GraphicMI.Ram.ChildCheck

/-!
# Child presentations and the exact leaf criterion

The compact child is a presentation of the restriction under the sorted
composition of edge embeddings. Its header is sufficient for the leaf
test. The body supplies the source needed for the next recursive call.
-/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep LGraph CentroidRoots

variable {m n N : ℕ} {V E : Type*} (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))
  {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}

theorem local_presentation :
    ∃ e, Presents G (graph G S) e (Restrict.index S) :=
  Compact.presents G _ Fin.val fun _ _ h => Fin.ext h

theorem compact : vertices G S ≤ 2*S.card :=
  (Compact.card_le (keys G S)).trans_eq (two_mul _).symm

theorem no_loops (hl : G.Loopless) : (graph G S).Loopless := by
  obtain ⟨e,he⟩ := local_presentation G S
  exact fun i h => hl _ ((he.src i).symm.trans ((congrArg e h).trans (he.dst i)))

theorem presented (h : Presents H G v f) :
    ∃ e, Presents H (graph G S) e ((Restrict.index S).trans f) := by
  obtain ⟨u,hu⟩ := local_presentation G S
  exact ⟨u.trans v, fun i => (congrArg v (hu.src i)).trans (h.src _),
    fun i => (congrArg v (hu.dst i)).trans (h.dst _)⟩

theorem retained_order [Preorder E] (hf : StrictMono f) :
    StrictMono ((Restrict.index S).trans f) := hf.comp (Restrict.index_mono S)

theorem global_rank (h : Presents H G v f) :
    (selected (graph G S) S.card).card = H.rank (S.map f) := by
  obtain ⟨_,he⟩ := presented G S h
  rw [← Restrict.labels S f,he.rank,LGraph.rank_eq_of_spanningForest (selected_spanning _)]

theorem leaf_meets_global {k w i : ℕ} {p : Program} (h : Presents H G v f)
    (hw : 1 < 2^w) (hp : p.procs[i]? = some leaf) :
    Meets w p i ((leafSpec k S.card (selected (graph G S) S.card).card
      (status (SplitOracle.atLeaf H k (S.map f)))).withCost fun _ _ => 32) := by
  rw [global_rank G S h,atLeaf_status,Finset.card_map]
  exact leaf_meets hw hp

theorem roots_source (hl : G.Loopless) (hs : S.card ≤ N) (x : ℕ) :
    rootsAt (graph G S) x ≤
      ⨆ D : Source (graph G S) N, Assn.list x (column (vertices G S) D.roots) := by
  rw [rootsAt,Assn.iSup_le_iff']
  intro r
  rw [Assn.pure_mul_le]
  intro hr
  exact Assn.le_iSup_of ⟨r,hr,no_loops G S hl,compact G S,by simpa using hs⟩ le_rfl

/-- The body can be passed to the stage builder. The count at `slot`
and the rank at `slot+1` are exactly the words read by `leaf`. -/
noncomputable def session (id : Fin m → ℕ) (out : ℕ) (D : Source (graph G S) N) :=
  let slot := out+3*m
  let c := S.card
  let K := graph G S
  Assn.list out (filtered S id) * (slot ↦ c) *
    (Assn.list (out+c) (srcCells K) * Assn.list (out+c+c) (dstCells K) *
    (slot+1 ↦ (selected K c).card) * Assn.list (slot+1+1) (CentroidRoots.bits (selected K c)).toList *
    Assn.list (slot+1+1+c) (column (vertices G S) D.roots))

theorem ready_source (hl : G.Loopless) (hs : S.card ≤ N) (id : Fin m → ℕ) (out : ℕ) :
    ready G S id out ≤ ⨆ D : Source (graph G S) N, session G S id out D := by
  unfold ready initialized
  have hm := roots_source G S hl hs (out+3*m+1+1+S.card)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hm)) ?_
  rw [Assn.mul_iSup,Assn.mul_iSup]
  rw [Assn.iSup_le_iff']
  intro D
  refine Assn.le_iSup_of D ?_
  simp only [session,bits_initial,mask_out]
  exact le_rfl

end GraphicMI.Ram.Child
