module

public import GraphicMI.Ram.ExchangeInsert

/-!
# Complete unit exchange on the WordRAM

The ordinary recovery plan uses these columns directly. For the scaled
plan they are taken from the chosen unit circulation after the Euler
passes. Both plans call the identical mask update procedure.
-/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Sep WordRAM.Std Gates Euler

variable {V E D O R : Type*} {G : LGraph V E} {N : Gates E O D} {m d w K : ℕ}
  (idx : E ≃ Fin m) (gd : D ≃ Fin d) {H : N.Realization G}
  (f : Arc E O D → ℕ) (bound : ℕ) (u : Vector Bool m) (active : E → Bool)
  [DecidableEq E] {T : Finset E} (L : Layout R H T K) (j : Fin K)

wram_def update (choose remove add reset : ℕ)
    (m,bound,cls,act,first,ta,tb,ea,eb,flow,up,out,msk,sel,start) {
  z := choose(m,cls,act,first,ta,tb,ea,eb,sel,start)
  z := remove(m,bound,sel,start,flow,up,out,msk)
  z := add(m,sel,msk)
  z := reset(sel,m,0)
  z := reset(start,m,0)
  return 0
}

def data (act first ta tb ea eb flow up out : ℕ) :=
  Assn.list act (bitList idx active) * Assn.list first (table idx (connector f)) *
    Assn.list ta (tags idx L false) * Assn.list tb (tags idx L true) *
    Assn.list ea (entries idx gd N false) * Assn.list eb (entries idx gd N true) *
    Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
    Assn.list out (labels idx gd H)

def updateSpec : Spec Unit where
  pre _ args := ⨆ (act : ℕ) (first : ℕ) (ta : ℕ) (tb : ℕ) (ea : ℕ) (eb : ℕ)
      (flow : ℕ) (up : ℕ) (out : ℕ) (msk : ℕ) (sel : ℕ) (start : ℕ),
    ⌜args = [m,bound,j.val,act,first,ta,tb,ea,eb,flow,up,out,msk,sel,start]⌝ *
      data idx gd f active L act first ta tb ea eb flow up out *
      Assn.list msk (mask idx u) * Assn.list sel (List.replicate m 0) *
      Assn.list start (List.replicate m 0)
  post _ args r := ⨆ (act : ℕ) (first : ℕ) (ta : ℕ) (tb : ℕ) (ea : ℕ) (eb : ℕ)
      (flow : ℕ) (up : ℕ) (out : ℕ) (msk : ℕ) (sel : ℕ) (start : ℕ),
    ⌜args = [m,bound,j.val,act,first,ta,tb,ea,eb,flow,up,out,msk,sel,start] ∧ r=0⌝ *
      data idx gd f active L act first ta tb ea eb flow up out *
      Assn.list msk (mask idx (L.maskUpdate idx u active bound f j).1) *
      Assn.list sel (List.replicate m 0) * Assn.list start (List.replicate m 0)

def time (m probes : ℕ) := 260*m+50*probes+220

theorem projected :
    let sel := selected f active L j
    let t := scan idx H f bound u sel m
    let y := L.maskUpdate idx u active bound f j
    unionMask idx t.1 sel = mask idx y.1 ∧ t.2 = y.2 := by
  dsimp only [scan]
  rw [suffix_all]
  exact ⟨merge_mask idx u _ (H.row bound f),rfl⟩

set_option maxHeartbeats 2400000 in
theorem update_meets {p : Program} {u₀ u₁ u₂ u₃ u₄ u₅ u₆ : ℕ}
    (hp : p.procs[u₀]? = some (update u₁ u₂ u₃ u₄))
    (hsel : p.procs[u₁]? = some select) (hremove : p.procs[u₂]? = some (clearRows u₅))
    (hadd : p.procs[u₃]? = some addRows) (hfill : p.procs[u₄]? = some fill)
    (hread : p.procs[u₅]? = some (readRow u₆)) (hchase : p.procs[u₆]? = some follow)
    (hw : 2 < 2^w) :
    Meets w p u₀ ((updateSpec idx gd f bound u active L j).withCost fun _ _ =>
      time m (L.maskUpdate idx u active bound f j).2) := by
  let picked := selected f active L j
  let v := (scan idx H f bound u picked m).1
  have h1 := select_meets idx gd f active L j hsel (by omega : 1 < 2^w)
  have h2 := clear_meets idx gd H f bound u picked hremove hread hchase (by omega : 1 < 2^w)
  have h3 := add_meets idx v picked hadd hw
  have h4 := fill_meets (w := w) hfill
  have hs := bitList_length idx picked
  have ht : (starts idx gd f N).length = m := table_length _ _
  obtain ⟨heq,hcnt⟩ := projected idx f bound u active L j
  sep_enter
  sep_apply data.eq_def idx gd f active L act first ta tb ea eb flow up out
  sep_step from (List.replicate m 0,List.replicate m 0)
  sep_step from ()
  sep_step from ()
  sep_step from (bitList idx picked,0)
  sep_step from (starts idx gd f N,0)
  sep_apply (data.eq_def idx gd f active L act first ta tb ea eb flow up out).symm
  sep_run
  unfold time; unfold picked at *; omega

end GraphicMI.Ram.Exchange
