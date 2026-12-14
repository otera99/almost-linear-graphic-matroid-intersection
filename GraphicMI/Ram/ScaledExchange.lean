module

public import GraphicMI.Ram.ScaledColumns

/-!
# One scaled exchange, from the closed circulation to the new tree bitmap

The selector encodes the class in its low radix-K digit. A quotient
outside the dyadic sample range leaves all memory unchanged. In the
other branch the Euler routine replaces the circulation in place and
the exchange routine reads its three relevant segments directly.
-/

@[expose] public section
namespace GraphicMI.Ram.ScaledExchange

open WordRAM WordRAM.Sep Gates Gates.Layout

wram_def step (sample swap : ℕ) (m,o,g,bound,K,r,D,i,src,dst,flow,ta,tb,ea,eb,up,out,msk,tmp) {
  j := i/K
  if j < D {
    n := 1+(m+(o+(g+g)))
    t := (o+g)+((m+m)+(g+g))+m
    z := sample(n,t,src,dst,flow,tmp,tmp+n,tmp+n+2*t,r,j)
    z := swap(m,bound,i%K,flow+o+g+m+m+g+g,flow+o+g,ta,tb,ea,eb,flow+o+g+m+m,up,out,msk,tmp,tmp+m)
  }
  return 0
}

def block (k : ℕ) : List Stmt :=
  [step (k+1) (k+2), Euler.sampleFlow (k+3), Exchange.update (k+4) (k+5) (k+6) (k+7),
   Euler.split (k+8) (k+9) (k+10) (k+7), Exchange.select, Exchange.clearRows (k+11),
   Exchange.addRows, Std.fill, Euler.prepare, Euler.traverse, Euler.round,
   Exchange.readRow (k+12), Exchange.follow]

theorem no_rand (k : ℕ) (b : Stmt) (hb : b ∈ block k) : b.NoRand := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

def time (m o g r : ℕ) :=
  Euler.sampleTime (size m o g) (count m o g) r + Exchange.time m g + 300

variable {V E D O R : Type*} {G : LGraph V E} {N : Gates E O D} {m o g K w d M : ℕ}
  (idx : E ≃ Fin m) (od : O ≃ Fin o) (gd : D ≃ Fin g) {H : N.Realization G}
  (f : Arc E O D → ℕ) (active : E → Bool) (bound : ℕ) (u : Vector Bool m)
  [DecidableEq E] {T F : Finset E} (L : Layout R H T K) (hd : 0 < d) (i : Fin (2*d*K))

def source (N : Gates E O D) :=
  Euler.endpoints (nodeId idx od gd) (arcId idx od gd) (N.network 1 0).closeTail

def target (N : Gates E O D) :=
  Euler.endpoints (nodeId idx od gd) (arcId idx od gd) (N.network 1 0).closeHead

def sampled (N : Gates E O D) :=
  match (updateIndex d K hd i).1 with
  | .inl j => sample idx od gd f active N j
  | .inr _ => closed f active

def result := L.scaledMaskUpdate idx (nodeId idx od gd) (arcId idx od gd) u active bound f hd i

def spec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (ta : ℕ) (tb : ℕ) (ea : ℕ) (eb : ℕ)
      (up : ℕ) (out : ℕ) (msk : ℕ) (tmp : ℕ),
    ⌜args = [m,o,g,bound,K,Nat.clog 2 d,2^Nat.clog 2 d,i.val,
        src,dst,flow,ta,tb,ea,eb,up,out,msk,tmp] ∧
      flow+count m o g < 2^w ∧ tmp+space m o g < 2^w⌝ *
    Assn.list src (source idx od gd N) * Assn.list dst (target idx od gd N) *
    Assn.list flow (loads idx od gd (closed f active)) *
    fixed idx gd L ta tb ea eb up out * Assn.list msk (Exchange.mask idx u) *
    Assn.free tmp (space m o g)
  post _ args z := ⨆ (src : ℕ) (dst : ℕ) (flow : ℕ) (ta : ℕ) (tb : ℕ) (ea : ℕ) (eb : ℕ)
      (up : ℕ) (out : ℕ) (msk : ℕ) (tmp : ℕ),
    ⌜args = [m,o,g,bound,K,Nat.clog 2 d,2^Nat.clog 2 d,i.val,
        src,dst,flow,ta,tb,ea,eb,up,out,msk,tmp] ∧ z=0⌝ *
    Assn.list src (source idx od gd N) * Assn.list dst (target idx od gd N) *
    Assn.list flow (loads idx od gd (sampled idx od gd f active hd i N)) *
    fixed idx gd L ta tb ea eb up out *
    Assn.list msk (Exchange.mask idx (result idx od gd f active bound u L hd i).1) *
    Assn.free tmp (space m o g)

theorem selected {j : Fin (2^Nat.clog 2 d)} (hj : (updateIndex d K hd i).1 = .inl j) :
    let z := sample idx od gd f active N j
    sampled idx od gd f active hd i N = z ∧
    result idx od gd f active bound u L hd i =
      L.maskUpdate idx u (bits z) bound (side z) (updateIndex d K hd i).2 := by
  rw [sampled,result,scaledMaskUpdate,hj]
  exact ⟨rfl,rfl⟩

theorem unchanged {j : Fin (2*d-2^Nat.clog 2 d)} (hj : (updateIndex d K hd i).1 = .inr j) :
    sampled idx od gd f active hd i N = closed f active ∧
      result idx od gd f active bound u L hd i = (u,0) := by
  rw [sampled,result,scaledMaskUpdate,hj]
  exact ⟨rfl,rfl⟩

variable [DecidableEq D] [DecidableEq O]

set_option maxHeartbeats 3600000 in
theorem step_meets {p : Program} {k : ℕ} (hp : p.HasAt k (block k))
    (hw : 2 < 2^w) (hf : ∀ a, f a < 2^w)
    (hc : (result idx od gd f active bound u L hd i).2 ≤ g) :
    Meets w p k ((spec idx od gd f active bound u L hd i w).withCost fun _ _ =>
      time m o g (Nat.clog 2 d)) := by
  have hp0 : p.procs[k]? = some (step (k+1) (k+2)) := hp 0 (by simp [block])
  have hk : 0 < K := Nat.pos_of_ne_zero (by
    intro he
    have hh := i.isLt
    have h0 : 2*d*K = 0 := by rw [he,Nat.mul_zero]
    omega)
  have hclosed : ∀ a, closed f active a < 2^w := by
    rintro (a|e)
    · exact hf a
    · simp only [closed,Sum.elim_inr]; split <;> omega
  sep_enter
  unfold space count size at h_1
  unfold count at h
  iterate 2 sep_step
  · subst j
    obtain ⟨a,ha,ha'⟩ := take_sample hd i (by omega)
    let z := sample idx od gd f active N a
    let cls := (updateIndex d K hd i).2
    have hcls := class_code hd i
    obtain ⟨hz,hu⟩ := selected idx od gd f active bound u L hd i ha
    rw [hu] at hc
    have hsample := Euler.sample_meets (nodeId idx od gd) (arcId idx od gd)
      (N.network 1 0).closeTail (N.network 1 0).closeHead (closed f active) a
      (p := p) (f := k+1) (cut := k+3) (build := k+8) (walk := k+9) (divide := k+10)
      (clear := k+7) (hp 1 (by simp [block])) (hp 3 (by simp [block])) (hp 8 (by simp [block]))
      (hp 9 (by simp [block])) (hp 10 (by simp [block])) (hp 7 (by simp [block])) hw
      (by unfold size count; omega) hclosed
    have hswap := Exchange.update_meets idx gd (side z) bound u (bits z) L cls
      (p := p) (u₀ := k+2) (u₁ := k+4) (u₂ := k+5) (u₃ := k+6) (u₄ := k+7)
      (u₅ := k+11) (u₆ := k+12) (hp 2 (by simp [block])) (hp 4 (by simp [block])) (hp 5 (by simp [block]))
      (hp 6 (by simp [block])) (hp 7 (by simp [block])) (hp 11 (by simp [block])) (hp 12 (by simp [block])) hw
    iterate 5 sep_step
    change n = size m o g at hn
    change t = count m o g at ht
    subst n t
    have hns : size m o g = 1+(m+(o+(g+g))) := rfl
    have hts : count m o g = (o+g)+((m+m)+(g+g))+m := rfl
    sep_apply workspace m o g tmp
    sep_step from ()
    have hsplit := split idx od gd L z (sample_bits idx od gd f active N a)
      flow ta tb ea eb up out
    sep_apply hsplit
    sep_apply (workspace m o g tmp).symm
    sep_apply work_pair m o g tmp
    sep_step from ()
    sep_apply (work_pair m o g tmp).symm
    sep_apply hsplit.symm
    sep_run
    all_goals simp only [hz,hu,z,cls]
    unfold time Exchange.time
    omega
  · subst j
    obtain ⟨a,ha⟩ := stay hd i (by omega)
    obtain ⟨hz,hu⟩ := unchanged idx od gd f active bound u L hd i ha
    sep_run
    unfold time
    omega

variable [Fintype E] [Fintype O] [Fintype D]

theorem step_valid {p : Program} {k : ℕ} (hp : p.HasAt k (block k))
    (hw : 2 < 2^w) (hf : ∀ a, f a < 2^w)
    (hu : ExchangeMask.support idx u = T)
    (ha : ∀ e, active e = true ↔ e ∈ F) (hT : G.SpanningForest T)
    (hr : (N.network d M).Routes F f) (hb : Fintype.card D ≤ bound) :
    Meets w p k ((spec idx od gd f active bound u L hd i w).withCost fun _ _ =>
      time m o g (Nat.clog 2 d)) ∧
    G.SpanningForest (ExchangeMask.support idx (result idx od gd f active bound u L hd i).1) := by
  have hk : 0 < K := Nat.pos_of_ne_zero (by
    intro he
    have hh := i.isLt
    have h0 : 2*d*K = 0 := by rw [he,Nat.mul_zero]
    omega)
  obtain ⟨hs,hc⟩ := (L.scaledMaskUpdate_spec (nodeId idx od gd) (arcId idx od gd)
    hu ha hT hr hb hd hk).1 i
  rw [Fintype.card_congr gd,Fintype.card_fin] at hc
  exact ⟨step_meets idx od gd f active bound u L hd i hp hw hf hc,hs⟩

theorem time_le (m o g r : ℕ) :
    time m o g r ≤ 5000*(m+o+g+1)*(r+1) := by
  unfold time Euler.sampleTime Euler.halfTime Exchange.time size count
  ring_nf
  omega

end GraphicMI.Ram.ScaledExchange
