module

public import GraphicMI.Ram.WriteArc

/-! An entire section with constant capacity, zero cost, and endpoints
that are either fixed or increase by one in each iteration. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

theorem arc_open (dst : ℕ) {i n : ℕ} (hi : i < n) :
    Assn.free (dst+i*15) ((n-i)*15) =
      Assn.free (dst+i*15) 15 * Assn.free (dst+(i+1)*15) ((n-(i+1))*15) := by
  rw [show (n-i)*15 = 15 + (n-(i+1))*15 by omega,Assn.free_add',
    show dst+i*15+15 = dst+(i+1)*15 by omega]

theorem arc_close (dst : ℕ) {n i : ℕ} (f : Fin n → Edge) (hi : i < n) :
    Assn.list dst (arcListWords ((List.ofFn f).take i)) *
      Assn.list (dst+i*15) (arcWords (f ⟨i,hi⟩)) =
    Assn.list dst (arcListWords ((List.ofFn f).take (i+1))) := by
  have h : i < (List.ofFn f).length := by simpa
  rw [List.take_add_one,List.getElem?_eq_getElem h,Option.toList_some,arcListWords_append,
    Assn.list_append,arcListWords_length,List.length_take,min_eq_left h.le,List.getElem_ofFn]
  simp [arcListWords]

wram_def plainArcs (wr : ℕ) (dst,n,a,da,b,db,c) {
  for i in 0 .. n {
    dst := wr(dst,a,b,c,0,0)
    a := a+da
    b := b+db
  }
  return dst
}

def plainRow (n a da b db c : ℕ) (i : Fin n) :=
  arcRow (a+i.val*da) (b+i.val*db) c 0

def plainSpec (w : ℕ) : Spec ℕ where
  pre n args := ⨆ (dst : ℕ) (a : ℕ) (da : ℕ) (b : ℕ) (db : ℕ) (c : ℕ),
    ⌜args = [dst,n,a,da,b,db,c] ∧ 1 < 2^w ∧ dst+n*15 < 2^w ∧
      a+n*da < 2^w ∧ b+n*db < 2^w⌝ * Assn.free dst (n*15)
  post n args r := ⨆ (dst : ℕ) (a : ℕ) (da : ℕ) (b : ℕ) (db : ℕ) (c : ℕ),
    ⌜args = [dst,n,a,da,b,db,c] ∧ r = dst+n*15⌝ *
      Assn.list dst (arcListWords (List.ofFn (plainRow n a da b db c)))

theorem plainArcs_meets {p : Program} {w f wr : ℕ}
    (hp : p.procs[f]? = some (plainArcs wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((plainSpec w).withCost fun n _ => 90*n+20) := by
  have hwr := writeArc_meets (w := w) hr
  sep_enter n with hw hdst ha hb
  sep_for fun i => ⟨[dst+i*15,n,a+i*da,da,b+i*db,db,c,i], i ≤ n, 80*(n-i)+6,
    [Assn.list dst (arcListWords ((List.ofFn (plainRow n a da b db c)).take i)),
     Assn.free (dst+i*15) ((n-i)*15)]⟩
  · have ha' := Nat.mul_le_mul_right da (Nat.succ_le_of_lt hhi)
    have hb' := Nat.mul_le_mul_right db (Nat.succ_le_of_lt hhi)
    have hz : signWord 0 = 0 := rfl
    have hz' : (0:ℤ).natAbs = 0 := rfl
    sep_apply arc_open dst hhi
    sep_step from (0:ℤ)
    have hclose := arc_close dst (plainRow n a da b db c) hhi
    unfold plainRow at hclose
    simp only [Nat.succ_mul] at ha' hb' ⊢
    sep_apply hclose
    sep_run
  · simp only [List.take_of_length_le (show (List.ofFn (plainRow n a da b db c)).length ≤ n by simp)]
    sep_run
  · simp [arcListWords]
    exact Assn.credits_le_gc (by omega)

end GraphicMI.Ram
