module

public import GraphicMI.Ram.ArborEntry
public import GraphicMI.Ram.Padded
public import WordRAM.Std.Array

/-! Create the sign and magnitude arrays of the unit profits from
initially zero space. No auxiliary arrays are part of the input. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM WordRAM.Sep WordRAM.Std TrialSetup
open Expr (reg const load bin)

wram_def fillArrays (fillP : ℕ) (base,count) {
  z := fillP(base,count,1)
  return base+count
}

def prepare := [fillArrays 3,fill]

theorem no_rand : ∀ s ∈ prepare, s.NoRand := by
  intro s h
  simp only [prepare,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> wram_no_rand

def spec (xs : List ℕ) (c w : ℕ) : Spec Unit where
  pre _ as' := ⌜as' = [xs.length,c] ∧ xs.length+c < 2^w⌝ *
    (Assn.list 0 xs * Assn.free xs.length (2^w-xs.length))
  post _ _ r := ⌜r = xs.length+c⌝ * (Assn.list 0 (xs ++ List.replicate c 1) *
    Assn.free (xs.length+c) (2^w-(xs.length+c)))

variable {p : Program} {w W c m n N b : ℕ} {xs : List ℕ} {G : LGraph (Fin n) (Fin m)}

theorem init_meets (hw : 1 < 2^w) (hp : p.HasAt 2 prepare) :
    Meets w p 2 ((spec xs c w).withCost fun _ _ => 14*c+40) := by
  have h₀ : p.procs[2]? = some (fillArrays 3) := hp.head
  have h₁ := fill_meets (p := p) (w := w) (f := 3) (hp 1 (by simp [prepare]))
  sep_enter obj
  have he : Assn.free xs.length (2^w-xs.length) = Assn.list xs.length (List.replicate c 0) *
      Assn.free (xs.length+c) (2^w-(xs.length+c)) := by
    rw [show 2^w-xs.length = c+(2^w-(xs.length+c)) by omega,Assn.free_add']
    rfl
  sep_apply he
  sep_step from (List.replicate c 0,1)
  simp only [Spec.withCost,spec,List.length_replicate,Assn.list_append,zero_add]
  sep_run

def initArgs := [reg 0,bin .add num num]
def init := Stmt.call 0 2 initArgs
def start (xs : List ℕ) := startState [xs.length] (initMem xs) 0

theorem initial (hl : xs.length < 2^W) (hx : ∀ v ∈ xs, v < 2^W) :
    WordsOk W (start xs) ∧
    Owned W Heap.empty (Assn.list 0 xs * Assn.free xs.length (2^W-xs.length)) (start xs) := by
  have hmem : ∀ i, initMem xs i < 2^W := by
    intro i
    by_cases hi : i < xs.length
    · rw [initMem,List.getD_eq_getElem _ _ hi]
      exact hx _ (List.getElem_mem hi)
    rw [zeroFrom_initMem xs i (by omega)]
    exact Nat.two_pow_pos _
  have hlist : ListAt (initMem xs) 0 (xs ++ List.replicate (2^W-xs.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem xs,(zeroFrom_initMem xs).listAt_replicate (by omega)⟩
  obtain ⟨g,hg,hi,hk⟩ := Assn.exists_list_of_listAt (w := W) hlist (by simp; omega)
  rw [Assn.list_append,zero_add] at hg
  exact ⟨wordsOk_startState (by simpa using hl) hmem,g,hg,Heap.disjoint_empty_right _,
    by rw [Heap.union_empty]; exact hi,hk⟩

theorem initialized {z : State} {t : ℕ} {ω : Bits} {y : ℕ}
    (hw : WordsOk W (start xs)) (hs : xs.length+c < 2^W)
    (hr : Runs W p ω init (start xs) .normal z t) (hpos : z.pos = (start xs).pos)
    (hreg : z.regs = Function.update (start xs).regs 0 y)
    (ho : Owned W Heap.empty ((spec xs c W).post () [xs.length,c] y) z) :
    z = start (xs ++ List.replicate c 1) := by
  let ys := xs ++ List.replicate c 1
  have hl : ys.length = xs.length+c := by simp [ys]
  obtain ⟨g,hg,hrest⟩ := ho
  obtain ⟨rfl,h⟩ := Assn.pure_mul_apply.mp hg
  have hh : Owned W Heap.empty (Assn.list 0 ys * Assn.free ys.length (2^W-ys.length)) z := by
    rw [hl]
    exact ⟨g,h,hrest⟩
  obtain ⟨hx,hy⟩ := (Raw.view hh).parts
  have hmem : z.mem = initMem ys := by
    funext i
    by_cases hi : i < ys.length
    · simpa using (hx.listAt i hi).trans (listAt_initMem ys i hi).symm
    rw [zeroFrom_initMem ys i (by omega)]
    by_cases hw' : i < 2^W
    · have hh := (listAt_replicate.mp hy.listAt) (i-ys.length) (by omega)
      rwa [Nat.add_sub_of_le (by omega : ys.length ≤ i)] at hh
    have he := hr.withHigh (start xs).mem hw
    rw [State.withHigh,memMix_self] at he
    have h₁ := congrArg (fun u => State.mem u i) (hr.det he).2.1
    exact h₁.trans ((memMix_of_ge (le_of_not_gt hw')).trans (zeroFrom_initMem xs i (by omega)))
  have heq : z.regs = (start ys).regs := by
    rw [hreg]
    funext i
    cases i <;> simp [start,startState,hl]
  change z = start ys
  cases z
  simp only [start,startState] at heq hmem hpos ⊢
  rw [heq,hmem,hpos]

theorem init_runs (ω : Bits) (hp : p.HasAt 2 prepare) (hs : 4+4*m < 2^W)
    (hx : ∀ v ∈ raw G N b, v < 2^W) :
    ∃ t, Runs W p ω init (start (raw G N b)) .normal (start (words G N b)) t ∧
      t ≤ 28*m+60 := by
  let xs := raw G N b
  have hl : xs.length = 4+2*m := raw_length
  have hh : xs.length+(m+m) < 2^W := by omega
  obtain ⟨hw,ho⟩ := initial (by have h := hl; omega : xs.length < 2^W) hx
  have he : evalArgs W (start xs) initArgs = some [xs.length,m+m] := by
    have h0 : num.eval W (start xs) = some m :=
      Expr.eval_load_of_eq (Expr.eval_const (Nat.two_pow_pos _)) (listAt_initMem xs 0 (by omega))
    simp only [initArgs,evalArgs,Expr.eval_add h0 h0 (by omega : m+m < 2^W),Expr.eval_reg]
    rfl
  have hpre : Owned W Heap.empty ((spec xs (m+m) W).pre () [xs.length,m+m]) (start xs) := by
    exact ho.mono (by intro g c h; exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hh⟩,h⟩)
  obtain ⟨z,t,y,hr,hpos,hreg,ht,hpost⟩ := Owned.call_at (x := ()) 0 ω hp no_rand
    (init_meets (by omega : 1 < 2^W) (Padded.placed 2 prepare)) hw he hpre
    (fun _ => Flat.mul (Flat.pure _) (Flat.mul (Flat.list _ _) (Flat.free _ _)))
  have h := initialized hw hh hr hpos hreg hpost
  subst z
  have ha : argsSize initArgs ≤ 15 := by decide
  exact ⟨_,hr,by omega⟩

end GraphicMI.Ram.ArborEntry
