module

public import GraphicMI.Ram.ChildPresentation

/-! Stable restriction, independent vertex compaction and the initial
forest on one side. The shared mask remains available to the caller. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep CentroidRoots Child

wram_def side (packP bootP : ℕ) (m,s,t,mask,x) {
  c := packP(m,s,mask,x)
  z := packP(m,t,mask,x+c)
  n := bootP(c,x,x+2*m)
  return n
}

def sideSpace (m : ℕ) := 17*m+1

variable {n m w f packP bootP : ℕ} {p : Program}
  (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))

noncomputable def sideSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (mask : ℕ) (x : ℕ),
    ⌜args = [m,s,t,mask,x] ∧ x+sideSpace m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list mask (Restrict.bitmap S) * Assn.free x (sideSpace m)
  post _ args r := ⨆ (s : ℕ) (t : ℕ) (mask : ℕ) (x : ℕ),
    ⌜args = [m,s,t,mask,x] ∧ r = vertices G S⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list mask (Restrict.bitmap S) * initialized (graph G S) x (x+2*m)

theorem side_space (x : ℕ) :
    Assn.free x (sideSpace m) = Assn.free x (2*m) *
      Assn.free (x+2*m) (Boot.scratch S.card+1) *
      Assn.free (x+2*m+(Boot.scratch S.card+1)) (15*(m-S.card)) := by
  have hs : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  rw [show sideSpace m = 2*m + ((Boot.scratch S.card+1) + 15*(m-S.card)) by
    unfold sideSpace Boot.scratch; omega,Assn.free_add',Assn.free_add' (x+2*m),mul_assoc]

theorem packed (x : ℕ) :
    Assn.list x (filtered S (fun i => (G.src i).val)) *
      Assn.list (x+S.card) (filtered S (fun i => (G.dst i).val)) =
      Assn.list x (List.ofFn (keys G S)) := by
  rw [keys,Compact.input_arrays,Assn.list_append,List.length_ofFn]
  rfl

def sideTime (m c : ℕ) := 120*m+Boot.bound c+180

set_option maxHeartbeats 1800000 in
theorem side_meets (hw : 7 < 2^w) (hp : p.procs[f]? = some (side packP bootP))
    (hg : p.procs[packP]? = some gather) (hb : p.HasAt bootP (bootBlock bootP)) :
    Meets w p f ((sideSpec G S w).withCost fun _ _ => sideTime m S.card) := by
  have ha := gather_meets S (fun i => (G.src i).val) (by omega : 1 < 2^w) hg
  have hs := boot_meets (keys G S) (graph G S) hb hw rfl
    (Compact.compacted_graph G (Restrict.index S) Fin.val)
  have hc : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have hn := Child.compact G S
  sep_enter ghost with hx
  unfold sideSpace at hx
  sep_apply side_space S x
  sep_apply show Assn.list s (srcCells G) = Assn.list s (data fun i => (G.src i).val) from rfl
  sep_step from (2*m)
  clear ha
  have ha := gather_meets S (fun i => (G.dst i).val) (by omega : 1 < 2^w) hg
  sep_apply show Assn.list t (dstCells G) = Assn.list t (data fun i => (G.dst i).val) from rfl
  sep_step from (2*m-S.card)
  subst_vars
  sep_apply packed G S x
  have hz : x+2*m+1+Boot.scratch S.card < 2^w := by unfold Boot.scratch; omega
  sep_step from ()
  sep_run
  unfold sideTime
  have ht := Boot.cost_le hn
  unfold vertices keys at ht
  omega
  exact hn_1

end GraphicMI.Ram.Normalize
