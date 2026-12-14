module

public import GraphicMI.Ram.ProjectLayout

/-! From solver slices and the gate layout to one updated forest mask.
The same entry covers the unscaled case with a zero-round halving. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots IndexOrder

wram_def advance (make move : ℕ) (m,n,o,g,H,K,r,D,i,raw,act,msk,x,z) {
  c := H*n
  a := (o+g)+((m+m)+(g+g))+m
  src := z+a*15
  dst := src+a
  loads := dst+a
  last := x+m+m+m+m+m+c
  q := make(z,m,o,g,x+m,x+m+m,last,last+c,src,dst,raw,act,loads)
  q := move(m,o,g,H*o,K,r,D,i,src,dst,loads,x+m+m+m,x+m+m+m+m,x+m,x+m+m,last+c,last+c+c,msk,loads+a)
  return 0
}

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (L : Side G T N) (F : Finset (Fin m)) (load : L.scene.Arc → ℕ)
    (d i : ℕ) (S : Finset (Fin m))

def spec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (raw : ℕ) (act : ℕ) (msk : ℕ) (x : ℕ) (z : ℕ),
    ⌜args = [m,n,L.o,L.g,levels N,classBudget N,Nat.clog 2 d,2^Nat.clog 2 d,i,raw,act,msk,x,z] ∧
      x + Wire.space m (cells n N) < 2^w ∧ z + space m L.o L.g < 2^w ∧
      levels N * L.o < 2^w⌝ *
    Wire.produced L x * Assn.list raw (tab L.order.arcs load) *
    Assn.list act (bitmap (Equiv.refl _) F) * Assn.list msk (CentroidRoots.bits T).toList *
    Assn.free z (space m L.o L.g)
  post _ args q := ⨆ (raw : ℕ) (act : ℕ) (msk : ℕ) (x : ℕ) (z : ℕ),
    ⌜args = [m,n,L.o,L.g,levels N,classBudget N,Nat.clog 2 d,2^Nat.clog 2 d,i,raw,act,msk,x,z] ∧ q=0⌝ *
    Assn.list raw (tab L.order.arcs load) * Assn.list act (bitmap (Equiv.refl _) F) *
    Assn.list msk (CentroidRoots.bits S).toList

def time (m o g d : ℕ) := 220*(sideLen m o g+m)+ScaledExchange.time m o g (Nat.clog 2 d)+900

set_option maxHeartbeats 2000000 in
theorem advance_meets {p : Program} {w f make move : ℕ} {ys : List ℕ}
    (hp : p.procs[f]? = some (advance make move))
    (ha : Meets w p make ((inputSpec L F load w).withCost fun _ _ => 220*len L+600))
    (hm : Meets w p move (L.call F load d i w S ys))
    (hw : 15 < 2^w) (hsize : sideSize m L.o L.g < 2^w) :
    Meets w p f ((spec L F load d i S w).withCost fun _ _ => time m L.o L.g d) := by
  sep_enter v with hx hz hbound
  have hc : levels N*n = cells n N := rfl
  have hb := L.output_count
  have hlevel : 1+Nat.clog 2 (2*N) = levels N := rfl
  have he : (L.o+L.g)+((m+m)+(L.g+L.g))+m = len L := rfl
  have he' : ScaledExchange.count m L.o L.g = len L := rfl
  have he'' : sideLen m L.o L.g+m = len L := rfl
  have hf : levels N * T.card = levels N * L.o := by rw [hb]
  have hs : space m L.o L.g = len L*15 + (len L + (len L + (len L +
      ScaledExchange.space m L.o L.g))) := rfl
  rw [Wire.space_eq] at hx
  rw [hs] at hz
  unfold time
  sep_apply slice L z
  sep_apply Wire.produced.eq_def L x
  iterate 6 sep_step
  subst_vars
  sep_step from (Wire.addr x m (cells n N))
  have hj : (L.buffer (Wire.addr x m (cells n N))).mem * Wire.extra L x =
      L.exchangeData (x+m+m+m) (x+m+m+m+m) (x+m) (x+m+m)
        (x+m+m+m+m+m+levels N*n+levels N*n) (x+m+m+m+m+m+levels N*n+levels N*n+levels N*n) *
      Assn.list (x+m+m+m+m+m+levels N*n) (L.wiring.exits.map optIndex) := ready L x
  sep_apply hj
  sep_step from ()
  sep_apply Side.exchangeData.eq_def L (x+m+m+m) (x+m+m+m+m) (x+m) (x+m+m)
    (x+m+m+m+m+m+levels N*n+levels N*n) (x+m+m+m+m+m+levels N*n+levels N*n+levels N*n)
  sep_run

theorem time_le (m o g d : ℕ) :
    time m o g d ≤ 6600*(m+o+g+1)*(Nat.clog 2 d+1) := by
  unfold time sideLen
  nlinarith [ScaledExchange.time_le m o g (Nat.clog 2 d)]

end GraphicMI.Ram.Project
