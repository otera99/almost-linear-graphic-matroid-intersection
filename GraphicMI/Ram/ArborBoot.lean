module

public import GraphicMI.Ram.ArborEmit

/-! One vertex compaction and one unit-budget forest per entire adaptive search. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep WordRAM.Std TrialSetup LGraph Fresh.Driver CentroidRoots

wram_def init (cp bootP : ℕ) (m,s,t,x) {
  q := cp(s,x,m)
  q := cp(t,x+m,m)
  n := bootP(m,x,x+m+m)
  return n
}

def initCode (f : ℕ) := [init (f+1) (f+2),copy] ++ Child.bootBlock (f+2)

def initTime (m : ℕ) := Boot.bound m + 50*m+240

variable {m n w f : ℕ} (G : LGraph (Fin n) (Fin m)) {p : Program} {σ : Bits}
    (s t x : ℕ)

def initPre :=
  Assn.list s (srcCells G) * Assn.list t (dstCells G) * Assn.free x (17*m+1)

noncomputable def initPost :=
  Assn.list s (srcCells G) * Assn.list t (dstCells G) * endpoints G x *
  Assn.list (x+m+m+1) (flags (graph G))

theorem initSpace :
    Assn.free x (17*m+1) = Assn.list x (List.replicate m 0) *
      Assn.list (x+m) (List.replicate m 0) * Assn.free (x+m+m) (Boot.scratch m+1) := by
  rw [show 17*m+1 = m+(m+(Boot.scratch m+1)) by unfold Boot.scratch; omega,
    Assn.free_add,Assn.free_add,mul_assoc]

theorem paired :
    Assn.list x (srcCells G) * Assn.list (x+m) (dstCells G) =
      Assn.list x (List.ofFn (key G)) := by
  rw [key,Compact.input_arrays,Assn.list_append,List.length_ofFn]
  rfl

set_option maxHeartbeats 1000000 in
theorem init_meets (hp : p.HasAt f (initCode f)) (hw : 7 < 2^w)
    (hx : x+(17*m+1) < 2^w) :
    Meets w p f ((finish [m,s,t,x] (vertices G) (initPre G s t x) (initPost G s t x)).withCost
      fun _ _ => initTime m) := by
  have h0 : p.procs[f]? = some (init (f+1) (f+2)) := hp.head
  have h1 := copy_meets (p := p) (w := w) (f := f+1) (hp 1 (by simp [initCode]))
  have hb : p.HasAt (f+2) (Child.bootBlock (f+2)) := by unfold initCode at hp; exact tail_at hp
  have h2 := Child.boot_meets (key G) (graph G) hb hw rfl (Compact.compacted_graph ..)
  have hs := src_length G
  have ht := dst_length G
  have hl := List.length_replicate (n := m) (a := (0:ℕ))
  have ha : Boot.scratch m = 15*m := by unfold Boot.scratch; omega
  have hv := vertices_le G
  have hc := Boot.cost_le (show vertices G ≤ 2*m by omega)
  unfold initPre initPost endpoints
  sep_enter ghost
  sep_apply initSpace (m := m) x
  sep_step from (srcCells G,List.replicate m 0)
  sep_step from (dstCells G,List.replicate m 0)
  sep_apply paired G x
  sep_step from ()
  sep_apply Child.initialized.eq_def (graph G) x (x+m+m)
  sep_run
  unfold initTime
  exact (Assn.noDebt_credits (by omega)).mul ((Assn.noDebt_pointsTo _ _).mul
    (Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)))

theorem clean_init (f : ℕ) : ∀ s ∈ initCode f, s.NoRand := by
  intro s hs
  simp only [initCode,Child.bootBlock,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_no_rand

theorem init_call (hp : p.HasAt f (initCode f)) (hw : 7 < 2^w)
    (hx : x+(17*m+1) < 2^w) :
    Call w p f [m,s,t,x] σ 0 ((initTime m:ENNReal)+1) (initPre G s t x)
      (·=vertices G) (fun _ => initPost G s t x) := by
  refine pure_call hp (clean_init f) (init_meets G s t x (Padded.placed _ _) hw hx) ?_
  unfold initPost endpoints
  repeat' first | apply Flat.list | apply Flat.mul

end GraphicMI.Ram.ArborTrial
