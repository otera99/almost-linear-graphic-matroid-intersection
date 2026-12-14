module

public import GraphicMI.Ram.ColorTwin
public import GraphicMI.Ram.ColorClosure
public import GraphicMI.Ram.ColorPublisher
import Mathlib.Tactic.Linarith

/-! Merge the root copies and omit unselected labels via harmless loops there. -/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open LGraph ColorPublisher

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    (B : G.Blocks k S) (e : Fin m)

def label (n x c v : ℕ) := if c = 0 ∨ v = x then 0 else n*(c-1)+v+1

theorem label_eq {x c u v i : ℕ} (hu : u < n) (hv : v < n) (hne : v ≠ x)
    (he : label n x c u = label n x (i+1) v) : c = i+1 ∧ u = v := by
  have hc : c ≠ 0 := by intro h; simp [h,label,hne] at he
  have hx : u ≠ x := by intro h; simp [h,label,hne] at he
  simp [label,hne,hc,hx] at he
  have hj : c-1 = i := by
    rcases lt_trichotomy (c-1) i with h | h | h
    · have := Nat.mul_le_mul_left n h
      nlinarith
    · exact h
    · have := Nat.mul_le_mul_left n h
      nlinarith
  rw [hj] at he
  omega

theorem active (i : Fin k) (f : Fin m) :
    atRow B k f = i.val+1 ↔ f ∈ B.assign i := by
  simpa only [colors,List.getElem_ofFn,Fin.eta] using ColorPublisher.selected B i f

theorem absent (f : Fin m) :
    atRow B k f = 0 ↔ f ∉ S := by
  simpa only [colors,List.getElem_ofFn,Fin.eta] using unused B f

theorem range (f : Fin m) : atRow B k f ≤ k := by
  by_cases he : f ∈ S
  · obtain ⟨i,h⟩ := (B.covers f).mp he
    rw [(active B i f).mpr h]
    exact i.isLt
  rw [(absent B f).mpr he]
  exact Nat.zero_le _

def value (a : Fin m → Fin n) (f : Fin m) :=
  label n (G.src e).val (atRow B k f) (a f).val

def merged : LGraph ℕ (Fin m) := ⟨value B e G.src,value B e G.dst⟩

def node (G : LGraph (Fin n) (Fin m)) (e : Fin m) (i : Fin k) (v : Fin n) :=
  label n (G.src e).val (i.val+1) v.val

@[simp] theorem node_root (i : Fin k) : node G e i (G.src e) = 0 := by simp [node,label]

@[simp] theorem node_ne {z : Fin n} (i : Fin k) (hz : z ≠ G.src e) :
    node G e i z ≠ 0 := by simp [node,label,Fin.val_ne_of_ne hz]

@[simp] theorem merged_root : (merged B e).src e = 0 := by simp [merged,value,label]

theorem value_eq (a : Fin m → Fin n) {i : Fin k} {f : Fin m} (hf : f ∈ B.assign i) :
    value B e a f = node G e i (a f) := by rw [value,(active B _ _).mpr hf]; rfl

theorem recover (a : Fin m → Fin n) {i : Fin k} {f : Fin m} {z : Fin n}
    (hz : z ≠ G.src e) (h : value B e a f = node G e i z) :
    f ∈ B.assign i ∧ a f = z := by
  obtain ⟨hc,hz⟩ := label_eq (i := i.val) (c := atRow B k f)
    (a f).isLt z.isLt (Fin.val_ne_of_ne hz) h
  exact ⟨(active B i f).mp hc,Fin.ext hz⟩

variable {d : ℕ → ℕ}

theorem discovery (h : Twin.Stamps e (merged B e) d) (i : Fin k) :
    G.Discovery (B.assign i) (G.src e) (d ∘ node G e i) := by
  intro z hj hn
  have h₀ := h.first
  rw [merged_root] at h₀
  have hz : 0 < d (node G e i z) := by
    have hc := G.joined_iff.mp hj (fun v => decide (0 < d (node G e i v))) (by
      intro f hf
      have ht := h.same f
      change 0 < d (value B e G.src f) ↔ 0 < d (value B e G.dst f) at ht
      rw [value_eq B e G.src hf,value_eq B e G.dst hf] at ht
      simp [Cross,ht])
    simpa [h₀] using hc
  obtain ⟨f,hf|hf⟩ := h.prev _ hz (by rw [merged_root]; exact node_ne e i hn)
  · obtain ⟨hm,hs⟩ := recover B e G.src hn hf.1
    refine ⟨_,⟨⟨f,hm,.inl ⟨hs,rfl⟩⟩,?_⟩⟩
    change d (node G e i (G.dst f)) < d (node G e i z)
    rw [← value_eq B e G.dst hm]
    exact hf.2
  · obtain ⟨hm,hs⟩ := recover B e G.dst hn hf.1
    refine ⟨_,⟨⟨f,hm,.inr ⟨rfl,hs⟩⟩,?_⟩⟩
    change d (node G e i (G.src f)) < d (node G e i z)
    rw [← value_eq B e G.src hm]
    exact hf.2

end GraphicMI.Ram.ColorPath
