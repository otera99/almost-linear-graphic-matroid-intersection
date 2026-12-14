module

public import GraphicMI.Ram.CentroidStart
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local IDs and traversal seeds from representative words

The grouping routine reads the entire compact vertex array once. The
seed of each region is the head of its bucket. This is also the first
vertex of the region in global order, without searching that order for
each region.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search Search.Indexed

variable {n m : ℕ} (key : Fin n → Fin n) (adj : Fin n → List (Fin n))

def reps := (List.finRange n).filter fun p => decide (key p = p)

def groups := Grouping.run some key (List.finRange n)

def bucket := Grouping.bag some (groups key)

def seed (p : Fin n) := (bucket key p).2.headD p

def block (p : Fin n) :=
  Grouping.make some key (seed key) adj (groups key) p

/-- The implementation shares the two output arrays of a single grouping pass. -/
def blocks :=
  let s := Grouping.run some key (List.finRange n)
  let start := fun p => (Grouping.bag some s p).2.headD p
  (reps key).map (Grouping.make some key start adj s)

theorem blocks_eq : blocks key adj = (reps key).map (block key adj) := rfl

theorem global : Numbering some (Finset.univ : Finset (Fin n)) :=
  ⟨by simp,fun h h' => Option.some.inj (h.trans h'.symm)⟩

theorem groups_ok : Grouping.Valid some key (groups key) (List.finRange n) :=
  Grouping.run_valid _ _ global (by simp) _ (List.nodup_finRange _) (by simp)

theorem bucket_order (p : Fin n) :
    (bucket key p).2 = (List.finRange n).filter fun v => decide (key v = p) := by
  have go (l : List (Fin n)) :
      (Grouping.bag some (Grouping.run some key l) p).2 =
        l.filter fun v => decide (key v = p) := by
    induction l with
    | nil => simp [Grouping.bag, Grouping.run, get_replicate]
    | cons x l ih =>
      have he : Grouping.run some key (x :: l) =
          Grouping.add some key (Grouping.run some key l) x := by simp [Grouping.run]
      rw [he, Grouping.add, Grouping.bag]
      dsimp only
      rw [get_put some global _ _ (Finset.mem_univ _), Function.update_apply]
      by_cases hx : key x = p
      · subst p
        simp [ih]
      · simp only [Grouping.bag] at ih
        simp [hx,Ne.symm hx,ih]
  exact go _

def localList (U : Finset (Fin n)) := (List.finRange n).filter fun x => decide (x ∈ U)

theorem local_mem (U : Finset (Fin n)) (x : Fin n) : x ∈ localList U ↔ x ∈ U := by
  simp [localList]

structure Classes (part : Fin n → Finset (Fin n)) (key : Fin n → Fin n) : Prop where
  fixed : ∀ x, key (key x) = key x
  mem : ∀ x y, key y = key x ↔ y ∈ part x

variable {part : Fin n → Finset (Fin n)} {key}

theorem Classes.list (h : Classes part key) (x : Fin n) :
    (bucket key (key x)).2 = localList (part x) := by
  rw [bucket_order,localList]
  congr 1
  funext y
  exact Bool.eq_iff_iff.mpr (by simp [h.mem])

theorem Classes.set (h : Classes part key) (x : Fin n) :
    (bucket key (key x)).2.toFinset = part x := by
  ext y
  rw [h.list,List.mem_toFinset,local_mem]

theorem Classes.head (h : Classes part key) (x y : Fin n) :
    seed key (key x) = (localList (part x)).headD y := by
  have hm := (local_mem (part x) x).mpr ((h.mem x x).mp rfl)
  rw [seed,h.list]
  cases he : localList (part x) with
  | nil => exact (List.not_mem_nil (he ▸ hm)).elim
  | cons => rfl

theorem Classes.details (h : Classes part key) (x : Fin n) :
    let b := block key adj (key x)
    b.n = (part x).card ∧ Numbering b.localId (part x) ∧
    b.seed = (localList (part x)).headD x ∧ b.fuel = budget adj (part x) := by
  have hv := groups_ok key
  refine ⟨?_,?_,h.head x x,?_⟩
  · rw [← h.set x]
    exact (hv.size _).trans (List.toFinset_card_of_nodup (hv.nodup _)).symm
  · rw [← h.set x]
    exact Grouping.numbering some key global (fun _ => by simp) hv _
  · rw [← h.set x]
    exact (List.sum_toFinset _ (hv.nodup _)).symm

variable {G : LGraph (Fin n) (Fin m)} {S : ℕ → ℕ} {T : Finset (Fin m)}

theorem Valid.classes (h : Valid G S) (P : TreeCuts G T) :
    Classes P.component (root (table n S)) :=
  ⟨h.fixed,h.components P⟩

/-- Direct interface to the reference assembly when its particular tie
convention is desired. The local IDs and all lengths come from the scan. -/
theorem Valid.reference_schedule (h : Valid G S) (ht : Tight G) (hl : G.Loopless)
    (P : TreeCuts G T) (start : Fin n → Fin n)
    (hseed : ∀ x y, (P.component x).toList.headD y = start x) :
    Schedule P 0 (Grouping.schedule some (root (table n S)) start
      (build G T.toList) (List.finRange n)) := by
  let k := root (table n S)
  let a := build G T.toList
  let mk := Grouping.make some k start a (groups k)
  have ready (x : Fin n) : Ready a (P.component x) (mk (k x)) := by
    obtain ⟨hc,hi,_,hb⟩ := (h.classes P).details a x
    refine ⟨hc,hi,?_,hb⟩
    intro y
    change _ = start (k x)
    have hm : k x ∈ P.hierarchy.block 0 x := (h.components P x _).mp (h.fixed x)
    rw [show P.component x = P.component (k x) from (P.hierarchy.block_eq _ _ _ hm).symm]
    exact hseed _ _
  constructor
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have hp' : k p = p := of_decide_eq_true (List.mem_filter.mp hp).2
    have hr := ready p
    rw [hp'] at hr
    exact ⟨_, Finset.mem_image_of_mem _ (show p ∈ endpoints G T by rw [support ht hl P]; simp),hr⟩
  · intro x _
    exact ⟨mk (k x),List.mem_map.mpr ⟨k x,List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true (h.fixed x)⟩,rfl⟩,ready x⟩

theorem Valid.reference (h : Valid G S) (ht : Tight G) (hl : G.Loopless)
    (P : TreeCuts G T) (N : ℕ) :
    let k := root (table n S)
    let start := fun x => (P.component x).toList.headD x
    let initial := Grouping.schedule some k start (build G T.toList) (List.finRange n)
    Accurate some (Assembly.assemble G some (List.finRange n)
      (Assembly.reference P N) initial T.toList) P := by
  apply Assembly.assemble_spec _ (direct ht hl P) (List.nodup_finRange n)
    (by simp [support ht hl P]) (Assembly.reference_spec P N)
  apply h.reference_schedule ht hl P
  intro x y
  obtain ⟨_,_,hb⟩ := describe_ready (build G T.toList) (P.hierarchy.block_nonempty 0 x)
  exact (hb.start y).trans (hb.start x).symm

end GraphicMI.Ram.CentroidRoots
