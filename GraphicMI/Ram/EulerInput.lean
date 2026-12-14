module

public import GraphicMI.Ram.EulerForward

/-! Copy the two load segments into an array for in-place Euler rounding.
Neither the original flow nor the candidate bitmap is mutated. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep WordRAM.Std IndexOrder CentroidRoots

wram_def prepare (make cp : ℕ) (buf,m,o,g,s,t,u,v,src,dst,raw,act,out) {
  q := make(buf,m,o,g,s,t,u,v,src,dst)
  n := (o+g)+((m+m)+(g+g))
  q := cp(raw,out,n)
  q := cp(act,out+n,m)
  return 0
}

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (L : Side G T N) (F : Finset (Fin m)) (load : L.scene.Arc → ℕ)

def len (L : Side G T N) := sideLen m L.o L.g + m

def inputSpec (w : ℕ) : Spec SideAddr where
  pre z args := ⨆ (buf : ℕ) (src : ℕ) (dst : ℕ) (raw : ℕ) (act : ℕ) (out : ℕ),
    ⌜args = [buf,m,L.o,L.g,z.s,z.t,z.u,z.v,src,dst,raw,act,out] ∧
      buf+len L*15 < 2^w ∧ sideSize m L.o L.g < 2^w ∧ out+len L < 2^w⌝ *
    (L.buffer z).mem * Assn.list raw (tab L.order.arcs load) *
    Assn.list act (bitmap (Equiv.refl _) F) *
    Assn.free buf (len L*15) * Assn.free src (len L) * Assn.free dst (len L) * Assn.free out (len L)
  post z args r := ⨆ (buf : ℕ) (src : ℕ) (dst : ℕ) (raw : ℕ) (act : ℕ) (out : ℕ),
    ⌜args = [buf,m,L.o,L.g,z.s,z.t,z.u,z.v,src,dst,raw,act,out] ∧ r = 0⌝ *
    (L.buffer z).mem * Assn.list raw (tab L.order.arcs load) *
    Assn.list act (bitmap (Equiv.refl _) F) *
    Assn.list src (Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeTail) *
    Assn.list dst (Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeHead) *
    Assn.list out (Euler.table L.indexed.arcs (RoutingNetwork.close F load))

theorem load_join (out : ℕ) :
    Assn.list out (tab L.order.arcs load) *
    Assn.list (out+sideLen m L.o L.g) (bitmap (Equiv.refl _) F) =
    Assn.list out (Euler.table L.indexed.arcs (RoutingNetwork.close F load)) := by
  have hh := close_table (Equiv.refl _) L.order.arcs F load
  rw [show Euler.table L.indexed.arcs (RoutingNetwork.close F load) = _ from hh,
    Assn.list_append]
  erw [length_tab]
  rfl

set_option maxHeartbeats 1200000 in
theorem prepare_meets {p : Program} {w f make cp : ℕ}
    (hw : 15 < 2^w) (hp : p.procs[f]? = some (prepare make cp))
    (hm : Meets w p make ((forwardSpec w m L.o L.g).withCost fun _ _ =>
      200*(sideLen m L.o L.g+m)+500)) (hc : p.procs[cp]? = some copy) :
    Meets w p f ((inputSpec L F load w).withCost fun _ _ => 220*len L+600) := by
  have hcopy := copy_meets (w := w) hc
  have hn : (tab L.order.arcs load).length = sideLen m L.o L.g := length_tab _ _
  have hl : (bitmap (Equiv.refl _) F).length = m := bitmap_length _ _
  have h1 := List.length_replicate (n := sideLen m L.o L.g) (a := (0:ℕ))
  have h2 := List.length_replicate (n := m) (a := (0:ℕ))
  have hs : (L.o+L.g)+((m+m)+(L.g+L.g)) = sideLen m L.o L.g := rfl
  sep_enter z with hbuf hsize hout
  unfold len at hbuf hout ⊢
  sep_apply Assn.free_add' out (sideLen m L.o L.g) m
  have hz (a n : ℕ) : Assn.free a n = Assn.list a (List.replicate n 0) := rfl
  sep_apply hz src (sideLen m L.o L.g + m)
  sep_apply hz dst (sideLen m L.o L.g + m)
  sep_apply hz out (sideLen m L.o L.g)
  sep_apply hz (out+sideLen m L.o L.g) m
  sep_step from (L.buffer z)
  sep_step
  sep_step from (tab L.order.arcs load,List.replicate (sideLen m L.o L.g) 0)
  sep_step from (bitmap (Equiv.refl _) F,List.replicate m 0)
  sep_apply load_join L F load out
  sep_apply congrArg (Assn.list src) (tails L)
  sep_apply congrArg (Assn.list dst) (heads L)
  sep_run

end GraphicMI.Ram.Project
