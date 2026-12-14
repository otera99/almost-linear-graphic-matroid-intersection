module

public import GraphicMI.Ram.ArborCheckProgram
public import GraphicMI.Ram.ArborResult

/-!
# Linear-time verification of the entire Theorem 2 output

The input is m, the two original endpoint columns, and any candidate
list. The answer is a single bit, equal to one exactly for a correct
answer in the output encoding. No compact numbering is supplied.
-/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep Indexed.Validate

namespace ArborCheck

variable {m n : ℕ} (G : LGraph (Fin n) (Fin m)) (raw : List ℕ)

theorem fields (h : raw.length = m+m+m+1) :
    ∃ a xs ys, xs.length = m ∧ ys.length = m+m ∧ raw = a :: (xs ++ ys) := by
  cases raw with
  | nil => simp at h
  | cons a l =>
    rw [List.length_cons] at h
    exact ⟨a,l.take m,l.drop m,by simp; omega,by simp; omega,by rw [List.take_append_drop]⟩

theorem main_meets (hg : G.Loopless) :
    let xs := input G raw
    Meets (wordSize 4 xs) prog 0 (inputSpec xs (extra (Trim.size G) m)
      [bit (ArborEntry.Answer G raw)] (cost m)) := by
  obtain ⟨_,hw,hs,hp,hb⟩ := fits G raw
  by_cases hr : raw.length = m+m+m+1
  · obtain ⟨a,xs,ys,hx,hy,rfl⟩ := fields raw hr
    exact full G xs ys hg hx hy hw hs hp hb
  · exact short G raw hw hr

theorem verify (hg : G.Loopless) (ω : Bits) :
    let xs := input G raw
    ∃ q t, RunsTo (wordSize 4 xs) prog xs ω [q] t ∧
      t ≤ 1300*(m+1)+2 ∧ q ≤ 1 ∧ (q = 1 ↔ ArborEntry.Answer G raw) := by
  obtain ⟨_,_,hs,_,_⟩ := fits G raw
  obtain ⟨t,hr,ht⟩ := runsTo_inputSpec (main_meets G raw hg) hs
    (fun _ hv => lt_two_pow_wordSize_of_mem (by decide) hv) (by simp) ω
  exact ⟨_,t,hr,ht,by unfold bit; split <;> decide,bit_eq _⟩

end ArborCheck

namespace ArborEntry
open ArborCheck

variable {m n e b γ H M : ℕ} {G : LGraph (Fin n) (Fin m)} {ys : List ℕ}

theorem Answer.words_le (h : Answer G ys) (hg : G.Loopless) :
    ∀ v ∈ ys, v ≤ m+1 := by
  have hl := h.length
  have ha := h.optimal _ (G.packing_singletons hg)
  rw [Fintype.card_fin] at ha
  intro v hv
  rw [← List.take_append_drop (m+1) ys,h.canonical,List.mem_append] at hv
  rcases hv with hv | hv
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    have hu : i < m+1 := by rw [List.length_take] at hi; omega
    rw [List.getElem_take]
    cases i with
    | zero =>
      have h0 : ys.getD 0 0 = ys[0] := List.getD_eq_getElem _ _ (by omega)
      rw [← h0]
      exact ha.trans (Nat.le_succ _)
    | succ i =>
      have hb := (h.index ⟨i,by omega⟩).2
      rw [List.getD_eq_getElem _ _ (by omega)] at hb
      exact hb.trans (ha.trans (Nat.le_succ _))
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    split <;> omega

theorem Answer.checked (h : Answer G ys) (hg : G.Loopless) (hn : Raw.Names G m e)
    (ω : Bits) :
    let xs := ArborCheck.input G ys
    wordSize 4 xs ≤ Repeat.upper 4 e * Ram.bits m ∧
    ∃ t, RunsTo (wordSize 4 xs) ArborCheck.prog xs ω [1] t ∧ t ≤ 1300*(m+1)+2 := by
  obtain ⟨q,t,hr,ht,_,he⟩ := verify G ys hg ω
  obtain rfl := he.mpr h
  have hl := h.length
  exact ⟨ArborCheck.width G ys hn (by omega) (fun v hv =>
    (h.words_le hg v hv).trans ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _))),
    t,hr,ht⟩

theorem RunsOn.checked {p : Program} {t : ℕ} {σ : Bits} {T risk : ENNReal}
    (h : RunsOn p γ H M b G T risk) (hg : G.Loopless) (hn : Raw.Names G m e)
    (hr : RunsTo (wordSize γ (inputWords G M b)) p (inputWords G M b) σ ys t)
    (ω : Bits) :
    let xs := ArborCheck.input G ys
    wordSize 4 xs ≤ Repeat.upper 4 e * Ram.bits m ∧
    ∃ s, RunsTo (wordSize 4 xs) ArborCheck.prog xs ω [1] s ∧ s ≤ 1300*(m+1)+2 :=
  (h.exact hr).checked hg hn ω

end ArborEntry
end GraphicMI.Ram
