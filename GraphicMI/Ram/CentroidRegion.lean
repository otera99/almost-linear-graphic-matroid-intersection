module

public import GraphicMI.Ram.CentroidDfs

/-!
# A complete region of the centroid decomposition

The first walk starts at the prescribed seed, the second at the exact
selected median. Three shared tree-arc arrays hold the current reverse
discovery sequence. All arrays can be reused for subsequent regions.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Region

open LGraph TreeCuts Search Median EntryScan Dfs WordRAM WordRAM.Sep WordRAM.Std

wram_def write (visitP computeP emitP : ℕ)
    (fuel,r,p,len,d,fst,src,dst,label,nxt,key,seen,seen2,a,ps,cs,ls,s,z,ex,pa,br) {
  q := visitP(fuel,r,p,len,fst,src,dst,label,nxt,key,seen,a,ps,cs,ls)
  c := computeP(len,r,ps,cs,s,z)
  q := visitP(fuel,c,p,len,fst,src,dst,label,nxt,key,seen2,a,ps,cs,ls)
  q := emitP(len,c,d,ps,cs,ls,ex,pa,br)
  return c
}

def prog : Program := ⟨[write 1 2 3,visit 4 5 6,compute 7 8 9,Columns.emit,
  follow,prepend,eligible,gather,propagate,minimum]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (U : Finset (Fin n)) (r p : Fin n) (key : Fin n → Fin n)
  (adj : Fin n → List (Fin n)) (inc : Columns.Inc n m) (a v u s z : Counts n)
  (t : Layer n m) (d : ℕ)

def first := walk D adj (region key p) r a (budget adj U)

def pick := selectMedian r (first D U r p key adj a).state.pairs

def second :=
  walk D adj (region key p) (pick D U r p key adj a) (first D U r p key adj a).stack (budget adj U)

def rows := Indexed.fill some inc t (pick D U r p key adj a)
  (second D U r p key adj a).state.pairs

theorem pick_eq (K : Selector G T) (hi : ∀ x, key x = p ↔ x ∈ U) :
    pick D U (K.seed U p) p key K.adj a = K.pick U p := by
  have he : region key p = fun x => decide (x ∈ U) := by
    funext x
    simp [region,hi]
  rw [pick,first,walk_state,he]
  rfl

theorem order (P : TreeCuts G T) (K : Selector G T)
    (hu : U.Nonempty) (hc : P.Region U) (hi : ∀ x, key x = p ↔ x ∈ U) :
    Order G T (pick D U (K.seed U p) p key K.adj a) U
      (second D U (K.seed U p) p key K.adj a).state.pairs := by
  unfold second
  rw [walk_state,pick_eq _ _ _ _ _ _ hi]
  exact Search.order _ _ K.incidence (by simp [region,hi]) (P.region_connected hc)
    (K.pick_spec P hc hu p).1

def spec : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs,ys,zs) args =>
    ⨆ (fst : ℕ) (src : ℕ) (dst : ℕ) (label : ℕ) (nxt : ℕ) (g : ℕ) (seen : ℕ) (seen2 : ℕ)
      (b : ℕ) (ps : ℕ) (cs : ℕ) (ls : ℕ) (mass : ℕ) (score : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [budget adj U,r.val,p.val,U.card-1,d,fst,src,dst,label,nxt,g,seen,seen2,b,ps,cs,ls,
      mass,score,ex,pa,br] ∧ xs.length = U.card-1 ∧ ys.length = U.card-1 ∧ zs.length = U.card-1⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list src (names D.src) * Assn.list dst (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list g (names key) * Assn.list seen (List.ofFn v) * Assn.list seen2 (List.ofFn u) *
    Assn.list b (List.ofFn a) *
    Assn.list ps xs * Assn.list cs ys * Assn.list ls zs *
    Assn.list mass (List.ofFn s) * Assn.list score (List.ofFn z) *
    Assn.list ex (Columns.exits t) * Assn.list pa (Columns.parents t d) * Assn.list br (Columns.branches t)
  post _ args ret :=
    let h := first D U r p key adj a
    let c := pick D U r p key adj a
    let l := second D U r p key adj a
    let t' := rows D U r p key adj inc a t
    let s' := Median.sizes s h.state.pairs
    let z' := word z s' (h.state.pairs.length+1) h.state.pairs
    ⨆ (fst : ℕ) (src : ℕ) (dst : ℕ) (label : ℕ) (nxt : ℕ) (g : ℕ) (seen : ℕ) (seen2 : ℕ)
      (b : ℕ) (ps : ℕ) (cs : ℕ) (ls : ℕ) (mass : ℕ) (score : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [budget adj U,r.val,p.val,U.card-1,d,fst,src,dst,label,nxt,g,seen,seen2,b,ps,cs,ls,
      mass,score,ex,pa,br] ∧ ret = c.val⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list src (names D.src) * Assn.list dst (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list g (names key) * Assn.list seen (List.ofFn (doneFlags v U)) *
    Assn.list seen2 (List.ofFn (doneFlags u U)) * Assn.list b (List.ofFn l.stack) *
    Assn.list ps (parent l.state.pairs) * Assn.list cs (child l.state.pairs) *
    Assn.list ls (Columns.labels inc l.state.pairs) *
    Assn.list mass (List.ofFn s') * Assn.list score (List.ofFn z') *
    Assn.list ex (Columns.exits t') * Assn.list pa (Columns.parents t' d) * Assn.list br (Columns.branches t')

/-- A single region's instructions, inclusive of both linked incidence scans. -/
def cost := 520*budget adj U + 296*U.card + 320

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 3500 in
theorem write_meets (P : TreeCuts G T) (K : Selector G T)
    (hu : U.Nonempty) (hc : P.Region U) (hi : ∀ x, key x = p ↔ x ∈ U)
    (hd : Represents D K.adj inc) (hl : Indexed.Labelled G T inc)
    (hv : ∀ x ∈ U, v x = 0) (hu' : ∀ x ∈ U, u x = 0)
    (hs : ∀ x, s x ≤ n) (hs' : ∀ x ∈ U, s x = 1) (hz : ∀ x ∈ U, z x = offset n)
    {M : Program} {w f visitP computeP emitP followP prependP testP gatherP scoreP minP : ℕ}
    (hw : 1 < 2^w) (hn : 4*n*n+n < 2^w) (hd' : n+d < 2^w)
    (hp : M.procs[f]? = some (write visitP computeP emitP))
    (h₁ : M.procs[visitP]? = some (visit followP prependP testP))
    (h₂ : M.procs[computeP]? = some (compute gatherP scoreP minP))
    (h₃ : M.procs[emitP]? = some Columns.emit)
    (h₄ : M.procs[followP]? = some follow)
    (h₅ : M.procs[prependP]? = some prepend)
    (h₆ : M.procs[testP]? = some eligible)
    (h₇ : M.procs[gatherP]? = some gather)
    (h₈ : M.procs[scoreP]? = some propagate)
    (h₉ : M.procs[minP]? = some minimum) :
    Meets w M f ((spec D U (K.seed U p) p key K.adj inc a v u s z t d).withCost
      fun _ _ => cost U K.adj) := by
  let r := K.seed U p
  let h := first D U r p key K.adj a
  let c := pick D U r p key K.adj a
  let l := second D U r p key K.adj a
  have hr : r ∈ U := K.mem U hu p
  have hc' : c ∈ U := by
    rw [show c = K.pick U p from pick_eq D U p key a K hi]
    exact (K.pick_spec P hc hu p).1
  have conn := P.region_connected hc
  have hf := visit_meets D U r p key K.adj inc a v K.incidence hr hd hi conn hv hw h₁ h₄ h₅ h₆
  have ho : Order G T r U h.state.pairs := by
    unfold h first
    rw [walk_state]
    exact Search.order _ _ K.incidence (by simp [region,hi]) conn hr
  have hmedian := compute_meets z s ho hs hs' hz hw hn h₂ h₇ h₈ h₉
  have ho' : Order G T c U l.state.pairs := order D U p key a P K hu hc hi
  have he := Columns.emit_meets t d inc l.state.pairs c ho' hl hw hd' h₃
  have hl₁ : h.state.pairs.length = U.card-1 := by rw [← ho.length,Nat.add_sub_cancel]
  have hl₂ : l.state.pairs.length = U.card-1 := by rw [← ho'.length,Nat.add_sub_cancel]
  have hxp := parent_length h.state.pairs
  have hyp := child_length h.state.pairs
  have hzp := Columns.labels_len inc h.state.pairs
  sep_enter ⟨xs,ys,zs⟩
  sep_step from (xs,ys,zs)
  clear hf
  sep_step from ()
  subst c_1
  have hf := visit_meets D U c p key K.adj inc h.stack u K.incidence hc' hd hi conn hu' hw h₁ h₄ h₅ h₆
  sep_step from (parent h.state.pairs,child h.state.pairs,Columns.labels inc h.state.pairs)
  sep_step from ()
  sep_run
  unfold cost
  omega

theorem meets (P : TreeCuts G T) (K : Selector G T)
    (hu : U.Nonempty) (hc : P.Region U) (hi : ∀ x, key x = p ↔ x ∈ U)
    (hd : Represents D K.adj inc) (hl : Indexed.Labelled G T inc)
    (hv : ∀ x ∈ U, v x = 0) (hu' : ∀ x ∈ U, u x = 0)
    (hs : ∀ x, s x ≤ n) (hs' : ∀ x ∈ U, s x = 1) (hz : ∀ x ∈ U, z x = offset n)
    {w : ℕ} (hw : 1 < 2^w) (hn : 4*n*n+n < 2^w) (hd' : n+d < 2^w) :
    Meets w prog 0 ((spec D U (K.seed U p) p key K.adj inc a v u s z t d).withCost
      fun _ _ => cost U K.adj) :=
  write_meets D U p key inc a v u s z t d P K hu hc hi hd hl hv hu' hs hs' hz
    (visitP := 1) (computeP := 2) (emitP := 3) (followP := 4) (prependP := 5)
    (testP := 6) (gatherP := 7) (scoreP := 8) (minP := 9)
    hw hn hd' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end GraphicMI.Ram.CentroidRoots.Region
