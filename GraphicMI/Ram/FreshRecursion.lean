module

public import GraphicMI.Ram.FreshDelegate

/-! # Correctness of the full recursive unit-profit procedure -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph Adaptive
open scoped ENNReal

set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

variable {V E : Type*} [DecidableEq E] {G : LGraph V E} {N b A k n q : ℕ}
    (C : Machine N b A) (D : Local G N) (name : E → ℕ)
    {σ : Bits} {z : Option (G.Blocks k D.edges)}

noncomputable def subtree (n k : ℕ) :=
  descend C.Q C.c (fixed G N b A) n () D k

noncomputable def charge {α : Type*} (t : Tree (Tape (N := N) b A) α) (σ : Bits) :=
  sampling (C.s.sampler A) (C.s.bill A) t σ

def Realizes (n k : ℕ) : Prop :=
  ∀ {σ : Bits} {q : ℕ} {z : Option (G.Blocks k D.edges)},
    read (C.s.sampler A) (C.subtree D n k) σ = some (q,z) →
    C.Serves D name k σ q (C.charge (C.subtree D n k) σ + C.scale*(units n D.m k:ℝ≥0∞)) z

theorem realizes_one (n : ℕ) : C.Realizes D name n 1 := by
  have h : C.subtree D n 1 = .ret (SplitOracle.atLeaf G 1 D.edges) := by
    cases n
    · rfl
    · simp [subtree,descend]
  intro σ q z he
  rw [h,read] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  apply C.leaf
  apply le_trans _ (self_le_add_left _ _)
  calc
    (100:ℝ≥0∞) ≤ C.scale := (show (100:ℝ≥0∞) ≤ 300 by norm_num).trans (self_le_add_left _ _)
    _ ≤ _ := le_mul_of_one_le_right (by simp) (by exact_mod_cast (show 1 ≤ units n D.m 1 by
      unfold units; omega))

theorem realizes_succ (hn : ∀ i, name i < C.M) (hk : 2 ≤ k) (hu : k ≤ N) (hd : k ≤ 2^(n+1))
    (ih : ∀ (D : Local G N) (l : ℕ), 1 ≤ l → l ≤ N → l ≤ 2^n → C.Realizes D name n l) :
    C.Realizes D name (n+1) k := by
  rw [pow_succ] at hd
  intro σ q z he
  simp only [subtree,descend,dite_eq_left (show 2 ≤ k ∧ k ≤ N from ⟨hk,hu⟩),split] at he ⊢
  obtain ⟨a,τ,s,ha,hf,rfl⟩ := (ask_iff _).mp he
  obtain ⟨u,L,v,R,hl,hr,rfl,rfl⟩ := fork_iff.mp hf
  let I := D.result C.Q C.c hk hu (fun _ => 1) τ
  let Z := D.answer C.Q C.c hk hu (fun _ => 1) τ
  let X := Classical.choice (D.hasSource I.toLeft)
  let Y := Classical.choice (D.hasSource I.toRight)
  let DL := D.child I.toLeft X
  let DR := D.child I.toRight Y
  have hm : I.toLeft.card+I.toRight.card ≤ D.m := by
    have h : Z.left.card + Z.right.card ≤ D.edges.card := by
      rw [←Finset.card_union_of_disjoint Z.disjoint]
      exact Finset.card_le_card Z.inside
    change (I.toLeft.map D.ix).card+(I.toRight.map D.ix).card ≤ _ at h
    simpa only [Finset.card_map,D.edges_card] using h
  have hL : C.Realizes DL name n (k/2) := ih DL _ (by omega) (by omega) (by omega)
  have hR : C.Realizes DR name n (k-k/2) := ih DR _ (by omega) (by omega) (by omega)
  unfold charge
  rw [sample_ask _ ha]
  erw [sample_fork (join := SplitOracle.assemble Z) (C.s.bill A) hl hr]
  intro mp x dst base j hh₁ hh₂ hh₃ hh₄ hh₅ hh₆
  refine Serves.mono (C := C) (D := D) (name := name) (σ := σ) (z := SplitOracle.assemble Z L R) ?_
    (C.combine_time (n := n) hk hm _ _ _) hh₁ hh₂ hh₃ hh₄ hh₅ hh₆
  intro mp x dst base j hh₁ hh₂ hh₃ hh₄ hh₅ hh₆
  refine C.branch D name hk hu hn ha ?_ hh₁ hh₂ hh₃ hh₄ hh₅ hh₆
  intro out ans base dst j ho hh hb hj
  have hkl : k/2+(k-k/2)=k := by omega
  have hy : Child.status (SplitOracle.assemble Z L R) =
      Child.verdict 1 D.m I.toLeft.card I.toRight.card (Child.status L) (Child.status R) := by
    erw [Child.assemble_status Z L R,D.edges_card]
    change Child.verdict 1 D.m (I.toLeft.map D.ix).card (I.toRight.map D.ix).card _ _ = _
    rw [Finset.card_map,Finset.card_map]
    rfl
  have hc := fun {st args hf ω} (r : ℕ) =>
    C.delegate (ans := ans) D name I.toLeft I.toRight X Y L R _ _ (fun _ => hm)
      ho (dst := dst) (by rwa [hkl]) hb hj (hL hl) (hR hr) hy (assemble name Z L R dst)
      (st := st) (args := args) (hf := hf) (ω := ω) r
  rw [hkl] at hc
  exact @hc

theorem realizes (hn : ∀ i, name i < C.M) (hk : 1 ≤ k) (hu : k ≤ N) (hd : k ≤ 2^n) :
    C.Realizes D name n k := by
  induction n generalizing D k with
  | zero =>
    have hk' : k = 1 := by rw [pow_zero] at hd; omega
    subst k
    intro σ q z hr; exact C.realizes_one D name 0 hr
  | succ n ih =>
    by_cases h : k = 1
    · subst k
      exact C.realizes_one D name (n+1)
    exact C.realizes_succ D name hn (by omega) hu hd (fun D l => ih D (k := l))

end GraphicMI.Ram.Fresh.Driver.Machine
