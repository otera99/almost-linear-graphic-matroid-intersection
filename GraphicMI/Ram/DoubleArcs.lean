module

public import GraphicMI.Ram.SideArcs

/-! The same gate writer serves both sides. In an intersection the left
orientation is reversed, whereas a split uses the forward direction on
both sides. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep

def sideSize (m o g : ℕ) := 1 + (m + (o + (g+g)))

structure SideBuffer (m o g : ℕ) where
  W : Wiring m o g
  s : ℕ
  t : ℕ
  u : ℕ
  v : ℕ

variable {m o g h j : ℕ}

def SideBuffer.mem (L : SideBuffer m o g) :=
  Assn.list L.s ((L.W.starts false).map optIndex) * Assn.list L.t ((L.W.starts true).map optIndex) *
  Assn.list L.u (L.W.exits.map optIndex) * Assn.list L.v (L.W.parents.map optIndex)

def doubleRows (L : SideBuffer m o g) (R : SideBuffer m h j)
    (k l M off : ℕ) (rev : Bool) :=
  L.W.rows k M off rev ++ R.W.rows l M (off+sideSize m o g) false

def doubleLen (m o g h j : ℕ) := sideLen m o g + sideLen m h j

@[simp] theorem double_length (L : SideBuffer m o g) (R : SideBuffer m h j)
    (k l M off : ℕ) (rev : Bool) :
    (doubleRows L R k l M off rev).length = doubleLen m o g h j := by
  rw [doubleRows,List.length_append,Wiring.rows_length,Wiring.rows_length]
  rfl

wram_def doubleArcs (side : ℕ) (dst,off,rev,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d) {
  dst := side(dst,off,rev,m,o,g,k,M,s,t,u,v)
  y := off + (1 + (m + (o + (g+g))))
  dst := side(dst,y,0,m,h,j,l,M,a,b,c,d)
  return dst
}

def doubleSpec (w m o g h j : ℕ) :
    Spec (Bool × SideBuffer m o g × SideBuffer m h j) where
  pre := fun (rev,L,R) args => ⨆ (dst : ℕ) (off : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v] ∧
      dst+doubleLen m o g h j*15 < 2^w ∧ off+sideSize m o g+sideSize m h j < 2^w⌝ *
    L.mem * R.mem * Assn.free dst (doubleLen m o g h j*15)
  post := fun (rev,L,R) args r => ⨆ (dst : ℕ) (off : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v] ∧
      r = dst+doubleLen m o g h j*15⌝ *
    L.mem * R.mem * Assn.list dst (arcListWords (doubleRows L R k l M off rev))

set_option maxHeartbeats 1000000 in
theorem doubleArcs_meets {p : Program} {w f side : ℕ}
    (hp : p.procs[f]? = some (doubleArcs side))
    (hs : ∀ m o g, Meets w p side ((sideSpec m o g w).withCost fun _ _ => 150*sideLen m o g+340)) :
    Meets w p f ((doubleSpec w m o g h j).withCost fun _ _ => 150*doubleLen m o g h j+740) := by
  have hleft := hs m o g
  sep_enter ⟨rev,L,R⟩ with hd hw
  unfold doubleLen at hd ⊢
  unfold sideSize at hw
  sep_apply split_arcs dst (sideLen m o g) (sideLen m h j)
  sep_apply (show L.mem = _ from SideBuffer.mem.eq_def L)
  sep_step from (rev,L.W)
  sep_step
  subst_vars
  clear hleft
  have hright := hs m h j
  have hz : false.toNat = 0 := rfl
  sep_apply (show R.mem = _ from SideBuffer.mem.eq_def R)
  sep_step from (false,R.W)
  have hj := join_arcs dst (L.W.rows k M off rev) (R.W.rows l M (off+sideSize m o g) false)
  rw [Wiring.rows_length] at hj
  unfold sideSize at hj
  sep_apply hj
  sep_apply (SideBuffer.mem.eq_def L).symm
  sep_apply (SideBuffer.mem.eq_def R).symm
  sep_run
  unfold doubleLen
  omega

end GraphicMI.Ram
