module

public import GraphicMI.Ram.PriceBuildArc

/-! Scan a numbered original network and the final flow vector. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

structure Rows (p : ℕ) where
  src : Fin p → ℕ
  dst : Fin p → ℕ
  cap : Fin p → ℕ
  cost : Fin p → ℤ

variable {p : ℕ}

namespace Rows

variable (R : Rows p)

def row (i : Fin p) := arcRow (R.src i) (R.dst i) (R.cap i) (R.cost i)

def edges := List.ofFn R.row

@[simp] theorem length_edges : R.edges.length = p := List.length_ofFn

def fields := arcListWords R.edges

def oriented (x : Fin p → ℕ) (n : ℕ) (rev : Bool) (i : Fin p) :=
  residual n (R.src i) (R.dst i) (R.cap i) (R.cost i) (x i) rev

theorem at_index (src : ℕ) {i : ℕ} (hi : i < p) :
    Assn.list src R.fields =
    Assn.list src (arcListWords (R.edges.take i)) *
    Assn.list (src+i*15) (arcWords (R.row ⟨i,hi⟩)) *
    Assn.list (src+(i+1)*15) (arcListWords (R.edges.drop (i+1))) := by
  have hi' : i < R.edges.length := by simpa
  rw [fields]
  conv_lhs => rw [← List.take_append_drop i R.edges,List.drop_eq_getElem_cons hi']
  rw [arcListWords_append,Assn.list_append,arcListWords_length,List.length_take,
    min_eq_left hi'.le,mul_assoc]
  have he : R.edges[i] = R.row ⟨i,hi⟩ := by simp [edges]
  rw [he]
  unfold arcListWords
  rw [List.flatMap_cons,Assn.list_append,arcWords_length,
    show src+i*15+15 = src+(i+1)*15 by omega]

end Rows

wram_def orient (oneP : ℕ) (dst,src,flow,n,p,rev) {
  for i in 0 .. p {
    last := oneP(dst,src+i*15,mem[flow+i],n,rev)
    dst := last
  }
  return dst
}

def orientSpec (w p : ℕ) : Spec (Rows p × (Fin p → ℕ) × Bool) where
  pre := fun (R,x,rev) args => ⨆ (dst : ℕ) (src : ℕ) (flow : ℕ) (n : ℕ),
    ⌜args = [dst,src,flow,n,p,rev.toNat] ∧ 15 < 2^w ∧ n < 2^w ∧
      src+p*15 < 2^w ∧ dst+p*15 < 2^w⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) * Assn.free dst (p*15)
  post := fun (R,x,rev) args v => ⨆ (dst : ℕ) (src : ℕ) (flow : ℕ) (n : ℕ),
    ⌜args = [dst,src,flow,n,p,rev.toNat] ∧ v = dst+p*15⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) *
    Assn.list dst (arcListWords (List.ofFn (R.oriented x n rev)))

set_option maxHeartbeats 1300000 in
theorem orient_meets {w f oneP wr : ℕ} {prog : Program}
    (hp : prog.procs[f]? = some (orient oneP))
    (ho : prog.procs[oneP]? = some (one wr)) (hr : prog.procs[wr]? = some writeArc) :
    Meets w prog f ((orientSpec w p).withCost fun _ _ => 210*p+20) := by
  have hone := one_meets (w := w) ho hr
  sep_enter ⟨R,x,rev⟩ with hw hn hs hd
  have hx : (List.ofFn x).length = p := List.length_ofFn
  sep_for (fun i (last : ℕ) => ⟨[dst+i*15,src,flow,n,p,rev.toNat,i,last], i ≤ p, 200*(p-i)+6,
    [Assn.list src R.fields, Assn.list flow (List.ofFn x),
     Assn.list dst (arcListWords ((List.ofFn (R.oriented x n rev)).take i)),
     Assn.free (dst+i*15) ((p-i)*15)]⟩) with last
  · have hrow := R.at_index src hhi
    unfold Rows.row at hrow
    have hval : (List.ofFn x)[i]'(by omega) = x ⟨i,hhi⟩ := by simp
    sep_apply hrow
    sep_apply arc_open dst hhi
    sep_step from (R.src ⟨i,hhi⟩, R.dst ⟨i,hhi⟩, R.cap ⟨i,hhi⟩, R.cost ⟨i,hhi⟩, rev)
    sep_apply hrow.symm
    have hclose := arc_close dst (R.oriented x n rev) hhi
    unfold Rows.oriented at hclose
    rw [hval]
    sep_apply hclose
    sep_run
  · simp only [List.take_of_length_le (show (List.ofFn (R.oriented x n rev)).length ≤ p by simp)]
    sep_run
  · simp [arcListWords]
    exact Assn.credits_le_gc (by omega)

end GraphicMI.Ram.PriceBuild
