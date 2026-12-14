module

public import GraphicMI.Ram.PackRun

/-! All instances of the packing body, at every permitted call address,
use one attempt and one sampling bill. The proof uses the same physical
ordering of the solver's ties and the original edge labels throughout. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM Fresh ScaledTrial Sampling
open Fresh.Driver (Machine)
open scoped ENNReal

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8192

variable {m n N b d ℓ w A f c D k : ℕ} {δ : ℝ} {p Q : Program}

private theorem combine {x y z : ℝ≥0∞} {t : ℕ} (h : y+z ≤ (t:ℝ≥0∞)) (i : ℕ) :
    x + y + z + i ≤ x + ((t+i:ℕ):ℝ≥0∞) := by
  rw [add_assoc x y z,Nat.cast_add,← add_assoc x (t:ℝ≥0∞)]
  exact add_le_add (add_le_add le_rfl h) le_rfl

theorem available (h : PackingBudget.Ready Q c D N (b+1) d ℓ w δ)
    (hQ : Q.IsDeterministic) (hp : p.HasAt f (code Q c f))
    (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ)
    (hm : m+m ≤ N) (hk : 2 ≤ k) (hu : k ≤ m) (hb : 0 < b)
    (hA : A ≤ N^d) (ha : 1 ≤ A) (hw : ∀ i, (a i).natAbs ≤ A) :
    Available G a p f w N b A (ForestRound.exponent D+2) k ℓ δ := by
  have hN := h.localRun.allow.1
  have hconst := Node.constant h.localRun
  have hM : m ≤ N := by omega
  have hi : Size G ≤ m := Normalize.live_le G G
  let s : Settings N (b+1) d w := ⟨hN,h.localRun.setup⟩
  let u := tree G a hm hk hu Q c D (b+1) A
  let bill := sampling (s.sampler A) (s.bill A) u
  let R := Fresh.attempt (s.sampler A) u
  let n₀ := count N (b+1) A (Size G) k
  have he : Estimate R (LGraph.Packed.Optimal a) bill n₀ (N^b) := by
    -- Only the program and its sampling distribution occur in the tree.
    let C := Node.machine m 5 (5+m) (parts hp).2.2 h.localRun hQ hA ha
      (by omega : 0+4 < 2^w) (le_refl ((N+2)^4))
    exact estimate G hm hk (hu.trans hM) a C ha hw hb
  obtain ⟨t,ht,hbudget⟩ := h.cost m A n₀ hA (count_le hi hu hM)
  have htime :
      (Node.charge N (b+1) w (ℓ+2) δ+300)*(Machine.units (Nat.clog 2 k) (Size G) k:ℝ≥0∞) +
        ((launchTime m (Size G)+600:ℕ):ℝ≥0∞) ≤ (t:ℝ≥0∞) := by
    exact le_trans (add_le_add (mul_le_mul_right (Nat.cast_le.mpr (units hi hu hM)) _)
      (Nat.cast_le.mpr (launch_le hi hm))) ht
  refine ⟨R,bill,t,n₀,envelope_count hi hu hM hN,he,hbudget,?_⟩
  intro j x st hf args q ω Z r hj hx hword hargs ho hread
  rw [zoom] at hx
  have hs := (zoom_step N j).trans (zoom_le hN hj)
  obtain ⟨z,v,last,hr,hcost,hpos,hregs,hl,hpost⟩ :=
    run G a x hm hk hu h.localRun hQ hp hA ha hw (h.stride A hA) hs hx Z
      (σ := skipBits st.pos ω) (q := q) hread r hword hargs ho (ω := ω) rfl
  have hlast := hl.trans_lt (Node.capacity h.localRun hs)
  have hbase := hx.trans_lt (Node.capacity h.localRun (by omega))
  refine ⟨z,v,last,hr,hcost.trans ?_,hpos,hregs,next_free G a x hpost hbase,hlast,?_,hpost⟩
  · exact combine (x := bill (skipBits st.pos ω)) htime (argsSize args)
  · rw [zoom]
    exact hl.trans (Nat.mul_le_mul_right _ (zoom_step N j))

end GraphicMI.Ram.PackTrial
