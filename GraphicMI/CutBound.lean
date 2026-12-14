module

public import GraphicMI.Gates

/-!
# Cut bound and routability

The auxiliary graph contains one edge per crossing gate or output.
Its connectivity is proved by descending induction on the depth of a
gate. The same proof gives the capacity-scaled version used in §7.
-/

@[expose] public section

namespace GraphicMI.Gates.Realization

variable {V E D O : Type*} {G : LGraph V E} {N : Gates E O D}
  (H : N.Realization G)

/-- A gate is represented by a shortcut to its local root. -/
def auxiliary : LGraph V (O ⊕ D) :=
  ⟨Sum.elim (G.src ∘ H.edge) H.child, Sum.elim (G.dst ∘ H.edge) H.root⟩

variable [Fintype O] [Fintype D] {S : Finset (Node E O D)}

theorem child_color (ht : sink ∉ S) (hc : N.Closed S) (c : V → Bool)
    (hcolor : ∀ i ∈ N.crossing S, ¬ H.auxiliary.Cross c i)
    (g : D) (hg : gate g false ∈ S) : c (H.child g) = c (H.root g) := by
  by_cases hout : gate g true ∈ S
  · have ho : output (N.exit g) ∈ S :=
      hc (.inr (g,false)) hout _ rfl
    have ha : Sum.inl (N.exit g) ∈ N.crossing S :=
      (N.mem_crossing S _).mpr ⟨ho, ht⟩
    have he : c (G.src (H.edge (N.exit g))) = c (G.dst (H.edge (N.exit g))) :=
      not_not.mp (hcolor _ ha)
    have hparent : c (H.child g) = c ((N.up g).elim (H.root g) H.child) := by
      rcases H.endpoints g with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rwa [h₁, h₂] at he
      · rw [h₁, h₂] at he
        exact he.symm
    apply hparent.trans
    cases h : N.up g with
    | none => rfl
    | some p =>
      have hp : gate p false ∈ S :=
        hc (.inr (g,true)) hout _ (by simp [target, h])
      obtain ⟨hroot, hlt⟩ := H.upward g p h
      exact (child_color ht hc c hcolor p hp).trans (congrArg c hroot)
  · have ha : Sum.inr g ∈ N.crossing S :=
      (N.mem_crossing S _).mpr ⟨hg, hout⟩
    exact not_not.mp (hcolor _ ha)
termination_by H.depth g

theorem endpoint_color (ht : sink ∉ S) (hc : N.Closed S) (c : V → Bool)
    (hcolor : ∀ i ∈ N.crossing S, ¬ H.auxiliary.Cross c i)
    (e : E) (he : input e ∈ S) (b : Bool) :
    c (endpoint G e b) = c (H.center e) := by
  have h := H.start e b
  cases heq : N.entry e b with
  | none =>
    rw [heq] at h
    exact congrArg c h
  | some g =>
    rw [heq] at h
    have hg : gate g false ∈ S :=
      hc (.inl (e,b)) he _ (by simp [target, heq])
    exact (congrArg c h.1).trans ((H.child_color ht hc c hcolor g hg).trans (congrArg c h.2))

include H in
/-- Lemma 16 for any set of labels, including cyclic sets. -/
theorem cut_bound (ht : sink ∉ S) (hc : N.Closed S) {J : Finset E}
    (hj : ∀ e ∈ J, input e ∈ S) : G.rank J ≤ (N.crossing S).card := by
  apply G.rank_le
  intro I hi hf
  apply G.card_le_of_cuts hf H.auxiliary (N.crossing S)
  intro c hcolor e he
  have h := H.endpoint_color ht hc c hcolor e (hj e (hi he))
  exact fun hne => hne ((h false).trans (h true).symm)

variable [Fintype E] [DecidableEq E] [DecidableEq O] [DecidableEq D]

include H in
/-- The scaled cut estimate is valid also for gates of capacity zero. -/
theorem route_of_rank {F : Finset E} {d M : ℕ} (hM : F.card ≤ M)
    (hrank : ∀ J ⊆ F, J.card ≤ G.rank J * d) :
    (N.network d M).Routable F := by
  apply (RoutingNetwork.routable_iff_cuts _ _).mpr
  intro S ht
  let J := F.filter fun e => (input e : Node E O D) ∈ S
  change J.card ≤ MaxFlow.cut fromNode N.toNode (N.capacity d M) S
  have hs : J ⊆ F := Finset.filter_subset _ _
  by_cases hsmall : MaxFlow.cut fromNode N.toNode (N.capacity d M) S < M
  · have hb := H.cut_bound (S := S) ht (N.small_cut hsmall) (J := J)
      (fun _ he => (Finset.mem_filter.mp he).2)
    exact (hrank J hs).trans
      ((Nat.mul_le_mul_right d hb).trans (N.crossing_le_cut S d M))
  · exact (Finset.card_le_card hs).trans (hM.trans (le_of_not_gt hsmall))

include H in
/-- Corollary 17, with the actual integral flow supplied by max-flow/min-cut. -/
theorem route_forest {F : Finset E} {M : ℕ} (hM : F.card ≤ M)
    (hf : G.Forest F) : (N.network 1 M).Routable F := by
  apply H.route_of_rank hM
  intro J hj
  rw [G.rank_forest (hf.mono hj), Nat.mul_one]

end GraphicMI.Gates.Realization
