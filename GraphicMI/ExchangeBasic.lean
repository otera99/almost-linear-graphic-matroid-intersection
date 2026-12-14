module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# Exchange classes from routed prefixes

The geometric input to Lemma 19 consists of the two branches of a label's
fundamental path and its disjoint routed prefix. Only labels in F matter.
All data about depths and branches of tree edges are local to a region.
-/

@[expose] public section

namespace GraphicMI

variable {E R : Type*} {K : ℕ}

def exchanged [DecidableEq E] (T C : Finset E) (f : E → E) : Finset E :=
  (T \ C.image f) ∪ C

def exchangeClass (F : Finset E) (tag : E → Fin K) (j : Fin K) : Finset E :=
  F.filter fun e => tag e = j

@[simp] theorem mem_exchangeClass {F : Finset E} {tag : E → Fin K} {j : Fin K} {e : E} :
    e ∈ exchangeClass F tag j ↔ e ∈ F ∧ tag e = j :=
  Finset.mem_filter

theorem exchangeClass_subset (F : Finset E) (tag : E → Fin K) (j : Fin K) :
    exchangeClass F tag j ⊆ F :=
  Finset.filter_subset _ _

/-- Data from the region decomposition and Observation 13.
The prefix ends with the assigned output edge. The rest of the fundamental
path is either closer to the root on this branch, or on the opposite branch. -/
structure ExchangeGeometry (R : Type*) (F : Finset E) (f : E → E) (path : E → Finset E) where
  region : E → R
  level : R → ℕ
  start : E → ℕ
  finish : E → ℕ
  pref : E → Finset E
  branch : R → E → ℕ
  depth : R → E → ℕ
  different : ∀ e ∈ F, start e ≠ finish e
  exit_mem : ∀ e ∈ F, f e ∈ pref e
  pref_sub : ∀ e ∈ F, pref e ⊆ path e
  exit_branch : ∀ e ∈ F, branch (region e) (f e) = start e
  separated : ∀ e ∈ F, ∀ i ∈ F, level (region e) = level (region i) →
    region e ≠ region i → Disjoint (path e) (path i)
  disjoint : ∀ e ∈ F, ∀ i ∈ F, region e = region i → i ≠ e → Disjoint (pref e) (pref i)
  remainder : ∀ e ∈ F, ∀ g ∈ path e, g ∉ pref e →
    (branch (region e) g = start e ∧ depth (region e) g < depth (region e) (f e)) ∨
    branch (region e) g = finish e

namespace ExchangeGeometry

variable {F : Finset E} {f : E → E} {path : E → Finset E}
  (G : ExchangeGeometry R F f path)

include G in
theorem assigned (e : E) (he : e ∈ F) : f e ∈ path e :=
  G.pref_sub e he (G.exit_mem e he)

def index (e : E) : ℕ :=
  2 * G.level (G.region e) + if G.start e < G.finish e then 0 else 1

/-- The fallback makes the tag total on labels outside F.
For active labels, the level bound rules it out. -/
def tag (hK : 0 < K) (e : E) : Fin K :=
  if h : G.index e < K then ⟨G.index e, h⟩ else ⟨0, hK⟩

theorem tag_val (hK : 0 < K) (e : E) (h : 2 * (G.level (G.region e) + 1) ≤ K) :
    (G.tag hK e).val = G.index e := by
  have hlt : G.index e < K := by unfold index; split <;> omega
  simp [tag, hlt]

private theorem same_class (hK : 0 < K)
    (hlevel : ∀ e ∈ F, 2 * (G.level (G.region e) + 1) ≤ K)
    {e i : E} (he : e ∈ F) (hi : i ∈ F) (ht : G.tag hK e = G.tag hK i) :
    G.level (G.region e) = G.level (G.region i) ∧
    (G.start e < G.finish e ↔ G.start i < G.finish i) := by
  have h := congrArg Fin.val ht
  rw [G.tag_val hK e (hlevel e he), G.tag_val hK i (hlevel i hi)] at h
  unfold index at h
  split at h <;> split at h <;> omega

/-- Smaller signed branch first, then greater depth first. -/
private def signedBranch (e : E) : ℤ :=
  if G.start e < G.finish e then (G.start e : ℤ) else -(G.start e : ℤ)

private def exitDepth (e : E) : ℕ :=
  G.depth (G.region e) (f e)

private def before (e i : E) : Prop :=
  G.signedBranch e < G.signedBranch i ∨
    (G.signedBranch e = G.signedBranch i ∧ G.exitDepth i < G.exitDepth e)

private theorem before_of_mem (hK : 0 < K)
    (hlevel : ∀ e ∈ F, 2 * (G.level (G.region e) + 1) ≤ K)
    {e i : E} (he : e ∈ F) (hi : i ∈ F) (ht : G.tag hK e = G.tag hK i)
    (hne : i ≠ e) (hpath : f i ∈ path e) : G.before e i := by
  obtain ⟨hl, hs⟩ := G.same_class hK hlevel he hi ht
  have hr : G.region e = G.region i := by
    by_contra h
    exact Finset.disjoint_left.mp (G.separated e he i hi hl h) hpath (G.assigned i hi)
  have hn : f i ∉ G.pref e :=
    fun h => Finset.disjoint_left.mp (G.disjoint e he i hi hr hne) h (G.exit_mem i hi)
  have hb : G.branch (G.region e) (f i) = G.start i := hr.symm ▸ G.exit_branch i hi
  have hrest := G.remainder e he (f i) hpath hn
  rw [hb] at hrest
  rcases hrest with ⟨ha, hd⟩ | ha
  · right
    constructor
    · simp only [signedBranch, hs, ha]
    · unfold exitDepth
      rwa [← hr]
  · left
    have hne' := G.different e he
    simp only [signedBranch, hs]
    split <;> omega

/-- The ordering argument of Lemma 19. Count strict predecessors to give a
natural-number rank. Ties are allowed where no dependency is present. -/
theorem triangular (hK : 0 < K)
    (hlevel : ∀ e ∈ F, 2 * (G.level (G.region e) + 1) ≤ K) (j : Fin K) :
    ∃ ord : E → ℕ, ∀ e ∈ exchangeClass F (G.tag hK) j,
      ∀ i ∈ exchangeClass F (G.tag hK) j,
        i ≠ e → f i ∈ path e → ord e < ord i := by
  classical
  let pred (e : E) := F.filter fun x => G.before x e
  refine ⟨fun e => (pred e).card, ?_⟩
  intro e he i hi hne hpath
  obtain ⟨heF, het⟩ := mem_exchangeClass.mp he
  obtain ⟨hiF, hit⟩ := mem_exchangeClass.mp hi
  have hei := G.before_of_mem hK hlevel heF hiF (het.trans hit.symm) hne hpath
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxF, hxe⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
    unfold before at hxe hei ⊢
    omega
  · intro h
    have hself : G.before e e :=
      (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨heF, hei⟩))).2
    simp [before] at hself

end ExchangeGeometry

end GraphicMI
