module

public import GraphicMI.Ram.PackCode

/-! Save the number of nonloop edges in register 12 while the weighted
node runs. It is needed again for the two-child verifier. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep

structure Regs (x : Addr) (m k : ℕ) (st : State) : Prop where
  edges : st.regs 0 = m
  base : st.regs 5 = x.base
  budget : st.regs 9 = k

structure Fields (x : Addr) (m k w : ℕ) (st : State) : Prop where
  dst : Arg.dst.eval w st = some (x.base+1)
  env : Arg.env.eval w st = some (x.env k)
  hdr : Arg.hdr.eval w st = some (x.hdr m k)
  root : Arg.root.eval w st = some (x.root m k)
  out : Arg.out.eval w st = some (x.out m k)

variable {m k w n N b A f : ℕ} {x : Addr} {G : LGraph (Fin n) (Fin m)} {a : Fin m → ℤ}
    {st : State} (hr : Regs x m k st) (hw : 18 < 2^w) (ho : x.out m k < 2^w)

include hr hw ho

theorem fields : Fields x m k w st := by
  have h := ho
  unfold Addr.out Addr.root Addr.mask Addr.hdr Addr.env Child.space at h
  have h₁ : x.env k = x.base+1+2*k := rfl
  have h₂ : x.hdr m k = x.env k+5+m+m := rfl
  have h₃ : x.root m k = x.hdr m k+5+m := rfl
  have cn {i : ℕ} (hi : i ≤ 18) := Expr.eval_const (st := st) (hi.trans_lt hw)
  have hm := Expr.eval_reg_of_eq (w := w) hr.edges
  have hk := Expr.eval_reg_of_eq (w := w) hr.budget
  have hd : Arg.dst.eval w st = some (x.base+1) :=
    Expr.eval_add (Expr.eval_reg_of_eq hr.base) (cn (by decide)) (by omega)
  have he : Arg.env.eval w st = some (x.env k) :=
    Expr.eval_add hd (Expr.eval_mul (cn (by decide)) hk (by omega)) (by omega)
  have hh : Arg.hdr.eval w st = some (x.hdr m k) :=
    Expr.eval_add (Expr.eval_add (Expr.eval_add he (cn (by decide)) (by omega)) hm (by omega))
      hm (by omega)
  have ht : Arg.root.eval w st = some (x.root m k) :=
    Expr.eval_add (Expr.eval_add hh (cn (by decide)) (by omega)) hm (by unfold Addr.mask; omega)
  exact ⟨hd,he,hh,ht,Expr.eval_add ht
    (Expr.eval_add (Expr.eval_mul (cn (by decide)) hm (by omega)) (cn (by decide)) (by omega)) ho⟩

theorem load_count (h : Raw.View (initialized G a x N b A k w) st) :
    Arg.count.eval w st = some (Normalize.live G G).card := by
  have hu : x.root m k+3*m < 2^w := by unfold Addr.out Child.space at ho; omega
  exact Expr.eval_load_of_eq (Expr.eval_add (fields hr hw ho).root
    (Expr.eval_mul (Expr.eval_const (by omega)) (Expr.eval_reg_of_eq hr.edges) (by omega)) hu)
    h.parts.1.parts.2.parts.1.parts.2.get

theorem node_eval {v : ℕ} (hv : st.regs 10 = v) :
    evalArgs w st Arg.node = some (ScaledTrial.Node.params (x.place m k) k v) := by
  have h := fields hr hw ho
  simp only [Arg.node,evalArgs,h.hdr,Expr.eval_reg_of_eq (w := w) hr.budget,
    Expr.eval_reg_of_eq (w := w) hr.edges,h.root,Expr.eval_reg_of_eq (w := w) hv,h.out]
  rfl

theorem verify_eval {c last : ℕ} (hc : st.regs 12 = c) (hl : st.regs 11 = last) :
    evalArgs w st Arg.verify =
      some [x.env k,0,c,k/2,k-k/2,x.out m k,last,x.base,x.base+1] := by
  have h := fields hr hw ho
  have hk : k < 2^w := by unfold Addr.out Addr.root Addr.mask Addr.hdr Addr.env at ho; omega
  have hreg := Expr.eval_reg_of_eq (w := w) hr.budget
  have h₁ : Arg.first.eval w st = some (k/2) :=
    Expr.eval_div hreg (Expr.eval_const (by omega)) hk
  have h₂ : Arg.right.eval w st = some (k-k/2) := Expr.eval_sub hreg h₁ hk
  simp only [Arg.verify,evalArgs,h.env,Expr.eval_const (st := st) (show 0 < 2^w by omega),
    Expr.eval_reg_of_eq (w := w) hc,h₁,h₂,h.out,Expr.eval_reg_of_eq (w := w) hl,
    Expr.eval_reg_of_eq (w := w) hr.base,h.dst]

end GraphicMI.Ram.PackTrial
