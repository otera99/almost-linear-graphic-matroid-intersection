module

public import GraphicMI.Ram.ColorMath

/-! Pack all verified forest descriptors into a single column. Each
label appears in at most one descriptor, so the sum of all inner loop
lengths is at most the original number of edges. -/

@[expose] public section

namespace GraphicMI.Ram.ColorPublisher

open WordRAM WordRAM.Sep LGraph Fresh.Driver

variable {m k w f : ℕ} {V : Type*} {G : LGraph V (Fin m)} {S : Finset (Fin m)}
    (B : G.Blocks k S) {p : Program}

wram_def publish (one : ℕ) (k,dst,out) {
  for i in 0 .. k {
    r := one(dst+2*i,out,i+1)
  }
  return 0
}

def code (f : ℕ) := [publish (f+1),row]

def spec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (dst : ℕ) (out : ℕ),
    ⌜args = [k,dst,out] ∧ dst+2*k < 2^w⌝ *
      Fresh.Driver.records Fin.val dst (List.ofFn B.assign) * Assn.free out m
  post _ args v := ⨆ (dst : ℕ) (out : ℕ),
    ⌜args = [k,dst,out] ∧ v = 0⌝ * Assn.list out (colors B)

set_option maxHeartbeats 1500000 in
theorem publish_meets (hw : 2 < 2^w) (hp : p.HasAt f (code f)) :
    Meets w p f ((spec B w).withCost fun _ _ => 100*(m+k)+100) := by
  have h0 : p.procs[f]? = some (publish (f+1)) := hp.head
  have h1 := row_meets (m := m) (p := p) (u := f+1) (w := w) (by omega)
    (hp 1 (by simp [code]))
  sep_enter ghost with hs
  sep_apply zero B out
  have hp0 : Fresh.Driver.records Fin.val dst (List.ofFn B.assign) = pending B dst 0 := by
    simp [pending]
  sep_apply hp0
  sep_for (fun i (r : ℕ) => ⟨[k,dst,out,i,r],i ≤ k,70*(k-i)+40*(m-spent B i)+5,
      [pending B dst i,Assn.list out (List.ofFn (atRow B i))]⟩) with r
  · let j : Fin k := ⟨i,hhi⟩
    have he : pending B dst i = record Fin.val (dst+2*i) (B.assign j) *
        pending B dst (i+1) := pending_step B dst j
    have ht : spent B (i+1) = (B.assign j).card + spent B i := spent_step B j
    have hs : paint (atRow B i) (i+1) (B.assign j) = atRow B (i+1) := atRow_step B j
    sep_apply he
    sep_step from (atRow B i,B.assign j)
  · have hle := spent_le B k
    sep_apply pending_end B dst
    sep_run

end GraphicMI.Ram.ColorPublisher
