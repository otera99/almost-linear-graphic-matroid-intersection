module

public import GraphicMI.Ram.TinyTable
public import GraphicMI.Ram.RawIntersection
public import GraphicMI.Ram.PairAlgorithm
public import GraphicMI.Ram.ArborResult

/-!
# Constant-time deterministic branches for empty and single-edge inputs

The uniform randomized programs already cover these sizes in expectation.
For fixed header and growth parameters, the machine width at these sizes
is bounded by an absolute constant, even if many vertices are isolated.
We specialize to a finite decision tree with one correct result per input.
The tree is a single deterministic program, independent of all graph data.
The construction is existential; its constant may be very large.
-/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM MeasureTheory

namespace Tiny

def Solves (q : Program) (γ B T : ℕ) (xs : List ℕ) (P : List ℕ → Prop) :=
  wordSize γ xs ≤ B ∧
  ∃ ys, P ys ∧ ∀ ω, ∃ t ≤ T, RunsTo (wordSize γ xs) q xs ω ys t

theorem compile (p : Program) {γ : ℕ} (hγ : 1 ≤ γ) (B : ℕ) :
    ∃ (q : Program) (T : ℕ), q.IsDeterministic ∧
      ∀ (xs : List ℕ) (P : List ℕ → Prop),
        wordSize γ xs ≤ B →
        (∀ {ω ys t}, RunsTo (wordSize γ xs) p xs ω ys t → P ys) →
        (∀ᵐ ω ∂coins, ∃ ys t, RunsTo (wordSize γ xs) p xs ω ys t) →
        Solves q γ B T xs P := by
  classical
  let possible (xs ys : List ℕ) := ∃ ω t, RunsTo (wordSize γ xs) p xs ω ys t
  let F (xs : List ℕ) := if h : ∃ ys, possible xs ys then h.choose else []
  refine ⟨table F γ B,cost F (keys γ B)+2,table_det _ _ _,?_⟩
  intro xs P hw he ha
  have h : ∃ ys, possible xs ys := by
    obtain ⟨ω,ys,t,hr⟩ := ha.exists
    exact ⟨ys,ω,t,hr⟩
  have hy : possible xs (F xs) := by
    rw [show F xs = h.choose by simp only [F,dite_eq_left h]]
    exact h.choose_spec
  obtain ⟨_,_,hr⟩ := hy
  refine ⟨hw,F xs,he hr,fun ω => ?_⟩
  obtain ⟨t,ht,hc⟩ := table_runs F hγ hw (output_fits (input_fits hγ _) hr) ω
  exact ⟨t,hc,ht⟩

theorem small {m H : ℕ} (hm : m ≤ 1) : H * Ram.bits m ≤ H * Ram.bits 1 :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

end Tiny

theorem Raw.tiny (h : Raw.Statement) (b e : ℕ) :
    ∃ (q : Program) (γ B M T : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧ q.IsDeterministic ∧
      ∀ {m n r A : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
        (a : Fin m → ℤ), m ≤ 1 → Raw.Names G m e → Raw.Names H m e →
        A ≤ (max m 2)^e → (∀ i, (a i).natAbs ≤ A) →
        Tiny.Solves q γ B T (Raw.inputWords G H a (max m M) (b+1) A)
          (Raw.Answer G H a A) := by
  obtain ⟨p,γ,C,M,hγ,hM,hp⟩ := h b e
  obtain ⟨_,_,hr⟩ := hp 1 one_pos
  obtain ⟨q,T,hd,hq⟩ := Tiny.compile p hγ (C * Ram.bits 1)
  refine ⟨q,γ,C * Ram.bits 1,M,T,hγ,hM,hd,?_⟩
  intro m n r A G H a hm hg hh hA ha
  have he := hr G H a hg hh hA ha
  exact hq _ _ (he.width.trans (Tiny.small hm)) he.exact he.halts

theorem PairEntry.tiny (h : PairEntry.Statement) (b e : ℕ) :
    ∃ (q : Program) (γ B M T : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧ q.IsDeterministic ∧
      ∀ {m n r A k l : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
        (a : Fin m → ℤ), m ≤ 1 → Raw.Names G m e → Raw.Names H m e →
        A ≤ (max m 2)^e → (∀ i, (a i).natAbs ≤ A) → 0 < k → 0 < l → k ≤ m → l ≤ m →
        Tiny.Solves q γ B T (PairEntry.words G H a M b A k l)
          (PairEntry.Answer G H a k l) := by
  obtain ⟨p,γ,C,M,hγ,hM,hp⟩ := h b e
  obtain ⟨_,_,hr⟩ := hp 1 one_pos
  obtain ⟨q,T,hd,hq⟩ := Tiny.compile p hγ (C * Ram.bits 1)
  refine ⟨q,γ,C * Ram.bits 1,M,T,hγ,hM,hd,?_⟩
  intro m n r A k l G H a hm hg hh hA ha hk hl hk' hl'
  have he := hr G H a hg hh hA ha hk hl hk' hl'
  exact hq _ _ (he.width.trans (Tiny.small hm)) he.exact he.halts

theorem ArborEntry.tiny (h : ArborEntry.Statement) (b e : ℕ) :
    ∃ (q : Program) (γ B M T : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧ q.IsDeterministic ∧
      ∀ {m n : ℕ} (G : LGraph (Fin n) (Fin m)),
        m ≤ 1 → G.Loopless → Raw.Names G m e →
        Tiny.Solves q γ B T (ArborEntry.inputWords G M b) (ArborEntry.Answer G) := by
  obtain ⟨p,γ,C,M,hγ,hM,hp⟩ := h b e
  obtain ⟨_,_,hr⟩ := hp 1 one_pos
  obtain ⟨q,T,hd,hq⟩ := Tiny.compile p hγ (C * Ram.bits 1)
  refine ⟨q,γ,C * Ram.bits 1,M,T,hγ,hM,hd,?_⟩
  intro m n G hm hg hn
  have he := hr G hg hn
  exact hq _ _ (he.width.trans (Tiny.small hm)) he.exact he.halts

end GraphicMI.Ram
