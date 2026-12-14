module

public import GraphicMI.Ram.CentroidMinimum
public import GraphicMI.CentroidSelector

/-!
# Exact median selection on a reverse discovery order

A shared pair of counters per vertex suffices. The cost depends only on
the number of vertices in this component, including the singleton case.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Median

open LGraph TreeCuts WordRAM WordRAM.Sep WordRAM.Std

wram_def compute (gatherP scoreP minP : ℕ) (len,root,ps,cs,a,b) {
  z := gatherP(len,ps,cs,a)
  z := scoreP(len,len+1,ps,cs,a,b)
  q := minP(len,root,cs,b)
  return q
}

def prog : Program := ⟨[compute 1 2 3,gather,propagate,minimum]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> wram_no_rand

variable {E : Type*} {n : ℕ} {G : LGraph (Fin n) E} {T : Finset E}
  {r : Fin n} {U : Finset (Fin n)} {es : Pairs n}

def spec (es : Pairs n) (r : Fin n) (z s : Counts n) : Spec Unit where
  pre _ args := ⨆ (ps : ℕ) (cs : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [es.length,r.val,ps,cs,a,b]⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) *
    Assn.list a (List.ofFn s) * Assn.list b (List.ofFn z)
  post _ args q := ⨆ (ps : ℕ) (cs : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [es.length,r.val,ps,cs,a,b] ∧ q = (selectMedian r es).val⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) *
    Assn.list a (List.ofFn (sizes s es)) *
    Assn.list b (List.ofFn (word z (sizes s es) (es.length+1) es))

set_option maxHeartbeats 900000 in
theorem compute_meets (z s : Counts n) (h : Order G T r U es)
    (hs : ∀ x, s x ≤ n) (hu : ∀ x ∈ U, s x = 1) (hz : ∀ x ∈ U, z x = offset n)
    {p : Program} {w f gatherP scoreP minP : ℕ} (hw : 1 < 2^w) (hn : 4*n*n+n < 2^w)
    (hp : p.procs[f]? = some (compute gatherP scoreP minP))
    (hg : p.procs[gatherP]? = some gather)
    (hp' : p.procs[scoreP]? = some propagate)
    (hm : p.procs[minP]? = some minimum) :
    Meets w p f ((spec es r z s).withCost fun _ _ => 186*U.card) := by
  have hl := h.length
  have hd : es.length + 1 ≤ n := h.length.trans_le (U.card_le_univ.trans_eq (by simp))
  have hc := region_bound h s hs hu
  have hgate := gather_meets s es hw (by omega) hc hg
  have hscore := propagate_meets es z (sizes s es) (es.length+1) hw hn hc hd (by omega)
    (fun e he => ⟨hz _ (touched h he).1,hz _ (touched h he).2⟩) hp'
  have hmin := minimum_meets (word z (sizes s es) (es.length+1) es) r es hw hm
  have heq := congrArg Fin.val (median h z s hs hz hu)
  sep_enter
  sep_step from ()
  sep_step from ()
  sep_step from ()
  sep_run

theorem meets (z s : Counts n) (h : Order G T r U es)
    (hs : ∀ x, s x ≤ n) (hu : ∀ x ∈ U, s x = 1) (hz : ∀ x ∈ U, z x = offset n)
    {w : ℕ} (hw : 1 < 2^w) (hn : 4*n*n+n < 2^w) :
    Meets w prog 0 ((spec es r z s).withCost fun _ _ => 186*U.card) :=
  compute_meets z s h hs hu hz (gatherP := 1) (scoreP := 2) (minP := 3) hw hn rfl rfl rfl rfl

open Search

def traversal (k : Selector G T) (U : Finset (Fin n)) (x : Fin n) : Pairs n :=
  (run k.adj (fun v => decide (v ∈ U)) (budget k.adj U) (init k.adj (k.seed U x))).pairs

theorem traversal_order (k : Selector G T) (hc : Connected G T U) (hu : U.Nonempty) (x : Fin n) :
    Order G T (k.seed U x) U (traversal k U x) :=
  order k.adj _ k.incidence (by simp) hc (k.mem U hu x)

theorem traversal_eq (k : Selector G T) (U : Finset (Fin n)) (x : Fin n) :
    selectMedian (k.seed U x) (traversal k U x) = k.pick U x := rfl

end GraphicMI.Ram.CentroidRoots.Median
