module

public import GraphicMI.Ram.ArborFinishFrame

/-! The terminal branch keeps the first color column live across the second
query. Rejection at either query returns without writing a certificate. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

variable {m n N b w ask emit T R j l r q : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    {a : Slots} {x : PackTrial.Addr} {σ : Bits} {Z : Option (Boundary G)}

set_option maxHeartbeats 1700000 in
theorem end_body (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost)
    (hq : ∀ k ≤ m, Query G p ask w N b R k (Q k) (bill k) T)
    (hp : p.HasAt emit (emitCode emit)) (ha : Bounds m n w a) (hj : j+4 ≤ (N+2)^1)
    (hx : x.base ≤ frontier N R j) (hr : r ≤ m) (hZ : ∀ B, Z = some B → Boundary.Valid B)
    (h : (Fresh.Arbor.finish Q r).read σ = some (q,Z)) :
    Body w p (endBody ask emit) (vs x a m N b (vertices G) l r) σ q
      (ticket Q bill r σ + endTime m T) (startAt G x a w) (fits w N R x.base (j+4))
      (ArborTrial.endAt G x a w Z) := by
  intro st hf ω hword hregs ho hσ
  obtain ⟨u,X,hu,hxq⟩ := (finish_iff Q).mp h
  have ho' : Owned w hf (startAt G x a w * 1) st := by rwa [mul_one]
  obtain ⟨v,i,y,hv,hvr,hvp,hi,⟨hy,hy',hyf⟩,ho₁,hseq⟩ :=
    stage (reg := 16) (slot := 5) (hq (r-1) (by omega)) (by omega : j+2 ≤ (N+2)^1)
      hx ha.flags hu hσ hword (eval_low ha hr hregs) ho' (by rw [hregs]; rfl) (by decide)
      (issue ask 17 16 Arg.upper (returning 18 emit Arg.emit))
  rw [mul_one] at ho₁
  cases X with
  | none =>
    obtain ⟨rfl,rfl⟩ := hxq
    have hret : Runs w p ω (.ret (.reg 16)) v (.returned y) v 2 :=
      ret_last (by rw [hvr,Function.update_self])
    have hnone := none_done (drop ho₁ (Flat.list _ _))
    exact ⟨v,_,y,hseq hret,(end_reject hi).trans (add_le_add_left (ticket_le Q bill r σ) _),
      hvp,⟨by omega,hy',hyf.trans (frontier_le (by omega))⟩,hnone⟩
  | some Y =>
    obtain ⟨d,H,rfl,hread,rfl⟩ := hxq
    rw [ticket_eq Q bill hu]
    have hu' : skipBits v.pos ω = skipBits u σ := by rw [hvp,← Fresh.offset_add,hσ]
    obtain ⟨z,s,last,hz,hzr,hzp,hs,⟨hl,hl',hlf⟩,ho₂,hseq₂⟩ :=
      stage (j := j+2) (x := restart x y) (reg := 17) (slot := 16)
        (hq r hr) hj hyf ha.flags hread hu' hv (eval_high hregs hvr)
        ho₁ (by rw [hvr,Function.update_self]; rfl) (by decide) (returning 18 emit Arg.emit)
    change y+m+1 ≤ last at hl
    cases H with
    | none =>
      have hret : Runs w p ω (.ret (.reg 17)) z (.returned last) z 2 :=
        ret_last (by rw [hzr,Function.update_self])
      have hnone := none_done (drop (drop ho₂ (Flat.list _ _)) (Flat.list _ _))
      exact ⟨z,_,last,hseq (hseq₂ hret),end_charge hi hs (by omega),
        by rw [hzp,hvp,Nat.add_assoc],⟨by omega,hl',hlf⟩,hnone⟩
    | some B =>
      have he := eval_emit hregs hvr hzr (by omega : x.base+1 < 2^w) (by omega)
      obtain ⟨z',t,hout,ht,hpos,hheap⟩ :=
        publish_final (ω := ω) Y B hp ha (hZ _ rfl) hz he ho₂
      exact ⟨z',_,last,hseq (hseq₂ hout),end_charge hi hs ht,
        by rw [hpos,hzp,hvp,Nat.add_assoc],⟨by omega,hl',hlf⟩,hheap⟩

end GraphicMI.Ram.ArborTrial
