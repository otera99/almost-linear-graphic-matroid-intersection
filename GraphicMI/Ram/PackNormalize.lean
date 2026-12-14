module

public import GraphicMI.Ram.PackMark
public import GraphicMI.Ram.NormalizeSide
public import GraphicMI.Ram.UnitEnv

/-! Build one compact input directly in the format used by the recursive
worker. The initial label scan and both endpoint gathers use the same
stable restriction. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep WordRAM.Std CentroidRoots Child Normalize

wram_def normalize (test gatherP bootP : ℕ) (m,s,t,mask,x) {
  c := test(m,s,t,mask,x)
  y := gatherP(m,s,mask,x+c)
  z := gatherP(m,t,mask,x+c+c)
  mem[x+3*m] := c
  n := bootP(c,x+c,x+3*m+1)
  return n
}

def normCode (f : ℕ) :=
  [normalize (f+1) (f+2) (f+3),mark,gather] ++ bootBlock (f+3)

theorem norm_no_rand (f : ℕ) : ∀ s ∈ normCode f, s.NoRand := by
  intro s hs
  simp only [normCode,bootBlock,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    wram_no_rand

variable {n m w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))

def normTime (m c : ℕ) := 240*m+Boot.bound c+350

noncomputable def normSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (mask : ℕ) (x : ℕ),
    ⌜args = [m,s,t,mask,x] ∧ x+Child.space m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.free mask m * Assn.free x (Child.space m)
  post _ args r := ⨆ (s : ℕ) (t : ℕ) (mask : ℕ) (x : ℕ),
    ⌜args = [m,s,t,mask,x] ∧ r = vertices G (live G G)⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) * ready G (live G G) Fin.val x

set_option maxHeartbeats 2600000 in
theorem normalize_meets (hw : 7 < 2^w) (hp : p.HasAt f (normCode f)) :
    Meets w p f ((normSpec G w).withCost fun _ _ => normTime m (live G G).card) := by
  let S := live G G
  have h₀ : p.procs[f]? = some (normalize (f+1) (f+2) (f+3)) := hp.head
  have h₁ : p.procs[f+1]? = some mark := hp 1 (by simp [normCode])
  have h₂ : p.procs[f+2]? = some gather := hp 2 (by simp [normCode])
  have h₃ : p.HasAt (f+3) (bootBlock (f+3)) := tail_at hp
  have htest := mark_meets G (by omega : 2 < 2^w) h₁
  have hb := boot_meets (keys G S) (graph G S) h₃ hw rfl
    (Compact.compacted_graph G (Restrict.index S) Fin.val)
  have hc : S.card ≤ m := live_le G G
  have hn := Child.compact G S
  sep_enter ghost with hx
  unfold Child.space at hx
  sep_apply Child.split_space S x
  sep_step from ()
  subst c
  have hg := gather_meets S (fun i => (G.src i).val) (by omega : 1 < 2^w) h₂
  sep_apply show Assn.list s (srcCells G) = Assn.list s (data fun i => (G.src i).val) from rfl
  sep_step from (3*m-S.card)
  clear hg
  have hg := gather_meets S (fun i => (G.dst i).val) (by omega : 1 < 2^w) h₂
  sep_apply show Assn.list t (dstCells G) = Assn.list t (data fun i => (G.dst i).val) from rfl
  sep_step from (3*m-S.card-S.card)
  sep_apply packed G S (x+S.card)
  sep_step
  have hz : x+3*m+1+1+Boot.scratch S.card < 2^w := by unfold Boot.scratch; omega
  sep_step from ()
  sep_apply (ready.eq_def G S Fin.val x).symm
  sep_run
  all_goals
    have ht := Boot.cost_le hn
    unfold vertices keys at ht
    try unfold normTime
    unfold S at *
    first | exact hn_1 | omega

end GraphicMI.Ram.PackTrial
