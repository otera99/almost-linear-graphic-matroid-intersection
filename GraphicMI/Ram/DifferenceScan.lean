module

public import GraphicMI.Ram.DifferenceMerge

/-!
# Processing the support of a transshipment

No order on the arcs is required. In particular a connected component
may acquire its absolute distance only on visiting the very last arc.
-/

@[expose] public section

namespace GraphicMI.Ram.Difference
open WordRAM WordRAM.Sep WordRAM.Std

structure Arcs (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  cost : Fin m → ℕ
  flow : Fin m → ℕ

namespace Arcs

variable {n m i : ℕ} (G : Arcs n m) (L : Labels)

def fromCells := List.ofFn fun j => (G.src j).val
def toCells := List.ofFn fun j => (G.dst j).val
@[simp] theorem from_length : G.fromCells.length = m := List.length_ofFn
@[simp] theorem to_length : G.toCells.length = m := List.length_ofFn

def Tight := ∀ j, 0 < G.flow j → G.cost j = L.diff (G.dst j) (G.src j)
def Linked (i : ℕ) (S : ℕ → ℕ) :=
  ∀ j : Fin m, j.val < i → 0 < G.flow j → S (G.src j) = S (G.dst j)
def Reaches (o : Fin n) := ∀ S, G.Linked m S → ∀ j < n, S j = S o

theorem linked_zero : G.Linked 0 id := by simp [Linked]

variable {G} {S S' : ℕ → ℕ}

theorem Linked.skip (h : G.Linked i S) (hi : i < m) (hf : G.flow ⟨i,hi⟩ = 0) :
    G.Linked (i+1) S := by
  intro j hj he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | hl
  · exact h j hl he
  obtain rfl : j = ⟨i,hi⟩ := Fin.ext hl
  omega

theorem Linked.add (h : G.Linked i S) (hi : i < m) {r : ℕ}
    (hu : IsUnion n S (G.src ⟨i,hi⟩) (G.dst ⟨i,hi⟩) r S') :
    G.Linked (i+1) S' := by
  intro j hj he
  rw [hu.2 _ (G.src j).isLt,hu.2 _ (G.dst j).isLt]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | hl
  · rw [h j hl he]
  obtain rfl : j = ⟨i,hi⟩ := Fin.ext hl
  simp

variable (G)

def state (i a b : ℕ) : Assn :=
  ⨆ S : ℕ → ℕ, ⌜G.Linked i S⌝ * forest L n a b S

theorem state_eq (i a b : ℕ) :
    G.state L i a b = ⨆ S : ℕ → ℕ, ⌜G.Linked i S⌝ * forest L n a b S := rfl

theorem state_intro {a b : ℕ} (h : G.Linked i S) :
    forest L n a b S ≤ G.state L i a b * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of S le_rfl)
  rw [Assn.pure_of_holds h,one_mul]

instance {a b : ℕ} : Affine (G.state L i a b) :=
  ⟨Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (no_debt _ _ _ _ _)⟩

wram_def scan (startP mergeP : ℕ) (a,b,n,m,lim,src,dst,cost,flow) {
  z := startP(a,b,n)
  for i in 0 .. m {
    if mem[flow+i] == 0 {
      skip
    } else {
      x := mem[src+i]
      y := mem[dst+i]
      c := mem[cost+i]
      z := mergeP(a,b,n,lim,x,y,c)
    }
  }
  return 0
}

def scanSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (b : ℕ) (src : ℕ) (dst : ℕ) (cost : ℕ) (flow : ℕ),
    ⌜args = [a,b,n,m,L.U,src,dst,cost,flow]⌝ *
    Assn.list a (List.replicate (2*n) 0) * Assn.list b (List.replicate n 0) *
    Assn.list src G.fromCells * Assn.list dst G.toCells *
    Assn.list cost (List.ofFn G.cost) * Assn.list flow (List.ofFn G.flow)
  post _ args v := ⨆ (a : ℕ) (b : ℕ) (src : ℕ) (dst : ℕ) (cost : ℕ) (flow : ℕ),
    ⌜args = [a,b,n,m,L.U,src,dst,cost,flow] ∧ v = 0⌝ * G.state L m a b

def scanCost (n m : ℕ) := 25*n + 90 + m*(mergeCost n+70)

set_option maxHeartbeats 1700000 in
theorem scan_meets {w : ℕ} {p : Program} {f startP initP findP mergeP : ℕ}
    (hw : 2 < 2^w) (hU : 4*L.U < 2^w) (ht : G.Tight L)
    (hp : p.procs[f]? = some (scan startP mergeP)) (hs : p.procs[startP]? = some (start initP))
    (hi : p.procs[initP]? = some ufInit) (hm : p.procs[mergeP]? = some (merge findP))
    (hf : p.procs[findP]? = some find) :
    Meets w p f ((G.scanSpec L).withCost fun _ _ => scanCost n m) := by
  have hstart := start_meets L n (w := w) (by omega) hs hi
  have hmerge := merge_meets L n hw hU hm hf
  have hs₁ := G.from_length
  have hs₂ := G.to_length
  have hs₃ : (List.ofFn G.cost).length = m := List.length_ofFn
  have hs₄ : (List.ofFn G.flow).length = m := List.length_ofFn
  sep_enter
  sep_step from ()
  sep_apply state_intro G L (a := a) (b := b) G.linked_zero
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[a,b,n,m,L.U,src,dst,cost,flow,t.1,i,t.2.1,t.2.2.1,t.2.2.2], i ≤ m,
      (m-i)*(mergeCost n+55)+5,
      [G.state L i a b,Assn.list src G.fromCells,Assn.list dst G.toCells,
       Assn.list cost (List.ofFn G.cost),Assn.list flow (List.ofFn G.flow)]⟩)
      with ⟨z,x,y,c⟩
  · sep_apply G.state_eq L i a b
    have hl : G.Linked i S := by assumption
    sep_step
    · simp only [List.getElem_ofFn] at hcond
      sep_apply state_intro G L (a := a) (b := b) (hl.skip hhi hcond)
      sep_run
    · simp only [List.getElem_ofFn] at hcond
      have he := ht ⟨i,hhi⟩ (Nat.pos_of_ne_zero hcond)
      iterate 3 sep_step
      simp only [fromCells,toCells,List.getElem_ofFn,he] at hx_1 hy_1 hc_1
      subst x_1 y_1 c_1
      sep_step
      have hu : IsUnion n S (G.src ⟨i,hhi⟩) (G.dst ⟨i,hhi⟩) z_1 S' := by assumption
      sep_apply state_intro G L (a := a) (b := b) (hl.add hhi hu)
      simp only [List.prod_cons,List.prod_nil,mul_one]
      rw [mul_comm]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by push_cast; wr_nlinarith))
  · sep_run
  · simp only [scanCost,Nat.sub_zero]
    push_cast
    wr_nlinarith

end Arcs
end GraphicMI.Ram.Difference
