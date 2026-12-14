module

public import GraphicMI.Ram.FlowWidth
public import GraphicMI.Ram.Clear

/-! Shared memory for sequences of calls. Each allocation starts before
the encoder and ends after the runner's private address space. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM MinCostFlow FlowDriver

structure Slot (N D : ℕ) where
  len : ℕ
  width : ℕ
  fits : len < 2^width
  small : width ≤ D * bits N

namespace Slot

variable {N D j r w b : ℕ}

def stop (q : Slot N D) (b : ℕ) := b + q.len + 1 + 2^q.width

def afterCalls (qs : List (Slot N D)) (b : ℕ) :=
  qs.foldl (fun a q => q.stop a) b

theorem bound (q : Slot N D) (hb : b ≤ frontier N D j) :
    q.stop b ≤ frontier N D (j+1) :=
  advance_encoded hb q.small q.fits

theorem all_bound (qs : List (Slot N D)) (hb : b ≤ frontier N D j) :
    afterCalls qs b ≤ frontier N D (j + qs.length) := by
  induction qs generalizing b j with
  | nil => exact hb
  | cons q qs ih =>
    rw [List.length_cons,show j+(qs.length+1) = j+1+qs.length by omega]
    exact ih (q.bound hb)

theorem at_call (hw : (r+D+1)*bits N ≤ w) (hb : b ≤ frontier N D j)
    (pre : List (Slot N D)) (q : Slot N D) (post : List (Slot N D))
    (hcount : j + (pre ++ q :: post).length + 1 ≤ (N+2)^r) :
    afterCalls pre b + q.len + 2^(q.width+1) + 2 ≤ 2^w ∧
      q.stop (afterCalls pre b) ≤ frontier N D (j + pre.length + 1) := by
  have h := all_bound pre hb
  refine ⟨room_encoded hw ?_ h q.small q.fits, q.bound h⟩
  rw [List.length_append,List.length_cons] at hcount
  omega

theorem clear_bound (qs : List (Slot N D)) (hb : b ≤ frontier N D j)
    (hcount : j + qs.length ≤ (N+2)^r) :
    12 * afterCalls qs b + 4 ≤ (N+2)^(r + D*2 + 5) :=
  le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (all_bound qs hb)) _)
    (frontier_poly N D _ r hcount)

end Slot

variable {Q p : Program} {args : List Expr} {c D N d t : ℕ}
  {I : Instance} {out xs : List ℕ}

def Hosted.slot (h : Hosted Q c D N args I out t) (hd : D ≤ d) : Slot N d where
  len := I.encode.length
  width := wordSize c I.encode
  fits := length_lt_two_pow_wordSize
    (positive_constant (h.2.2.1.choose_spec.1 (fun _ => false))) _
  small := h.2.2.1.choose_spec.2.1.trans (Nat.mul_le_mul_right _ hd)

/-- The initial part of the arena is left for the host's own arrays. -/
theorem Hosted.place (h : Hosted Q c D N args I out t) (hd : D ≤ d)
    {j r w b : ℕ} (hw : (r+d+1)*bits N ≤ w) (hb : b ≤ frontier N d j)
    (hj : j + 2 ≤ (N+2)^r) :
    b + I.encode.length + 2^(wordSize c I.encode + 1) + 2 ≤ 2^w ∧
      b + I.encode.length + 1 + 2^wordSize c I.encode ≤ frontier N d (j+1) :=
  ⟨room_encoded hw hj hb (h.slot hd).small (h.slot hd).fits,(h.slot hd).bound hb⟩

theorem Hosted.words (h : Hosted Q c D N args I out t) (hd : D ≤ d)
    {w : ℕ} (hw : (scale d+1)*bits N ≤ w) :
    I.maxCapacity < 2^w ∧ 2^I.limbWidth < 2^w := by
  obtain ⟨hn,hm,hu,hc⟩ := h.2.1
  have hk := (base_bound h.1.1 hn hm hu hc).trans (scale_bound N D)
  have hu' := hu.trans (below N (D+1))
  have hlt : scale D * bits N < w :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by unfold scale; omega) (Nat.succ_pos _)) hw
  have hc' : (D+1) * bits N < w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold scale; omega)) hlt
  exact ⟨hu'.trans_lt (Nat.pow_lt_pow_right (by decide) hc'),
    hk.trans_lt (Nat.pow_lt_pow_right (by decide) hlt)⟩

theorem tail_at {f : ℕ} {l m : List Stmt} (hp : p.HasAt f (l ++ m)) :
    p.HasAt (f+l.length) m := by
  intro i hi
  have hh := hp.get (i := l.length+i) (by rw [List.length_append]; omega)
  rw [← Nat.add_assoc, List.getElem_append_right (by omega)] at hh
  simp only [Nat.add_sub_cancel_left] at hh
  exact hh

/-- A relocatable block of procedures that can be included in a larger host. -/
def networkCode (Q : Program) (c f : ℕ) : List Stmt :=
  [runNetwork (f+1) (f+10) (f+8), encodeInstance (f+2) (f+3) (f+5),
   countBits (f+3), WordRAM.Std.log2 (f+4), WordRAM.Std.bitLength, emitAll (f+6),
   writeField (f+7), writeInt, readFlow (f+9), readNat] ++ runner Q c (f+10)

theorem Hosted.placed_meets (h : Hosted Q c D N args I out t) (hd : D ≤ d)
    {f w : ℕ} (hp : p.HasAt f (networkCode Q c f))
    (hx : Readback I out xs) (hw : (scale d+1)*bits N ≤ w)
    (hlim : w ≤ bits N / 4000 * bits N) :
    Meets w p f ((networkSpec w c I xs).withCost fun _ _ => t - 32) := by
  have hsl : p.HasAt (f+10) (runner Q c (f+10)) := tail_at hp
  obtain ⟨hu,hk⟩ := h.words hd hw
  apply h.runNetwork_meets hx hlim hu hk (en := f+1) (cnt := f+2) (lg := f+3)
    (bl := f+4) (emit := f+5) (one := f+6) (wr := f+7) (rd := f+8) (r := f+9)
    (sl := f+10)
  · exact hp.head
  · exact hp.get (i := 1) (by simp [networkCode])
  · exact hp.get (i := 2) (by simp [networkCode])
  · exact hp.get (i := 3) (by simp [networkCode])
  · exact hp.get (i := 4) (by simp [networkCode])
  · exact hp.get (i := 5) (by simp [networkCode])
  · exact hp.get (i := 6) (by simp [networkCode])
  · exact hp.get (i := 7) (by simp [networkCode])
  · exact hsl
  · exact hp.get (i := 8) (by simp [networkCode])
  · exact hp.get (i := 9) (by simp [networkCode])

end GraphicMI.Ram
