module

public import GraphicMI.CentroidTable
public import GraphicMI.Ram.IndexOrder
public import GraphicMI.Ram.Fields

/-! A layout of the gate network using only offsets and the numbered
gate, parent and output tables. Missing connectors are kept with
capacity zero. -/

@[expose] public section
namespace GraphicMI.Ram
open IndexOrder MinCostFlow

def arcRow (u v cap : ℕ) (z : ℤ) : Edge := ⟨u,v,0,cap,z⟩

def directed (off : ℕ) (rev : Bool) (i j cap : ℕ) : Edge :=
  if rev then arcRow (off+j) (off+i) cap 0 else arcRow (off+i) (off+j) cap 0

def routingRows {E V A : Type*} (q : CodeOrder V A) (L : RoutingNetwork E V A)
    (off : ℕ) (rev : Bool) :=
  tab q.arcs fun a => directed off rev (q.nodes (L.tail a)) (q.nodes (L.head a)) (L.cap a)

namespace GateOrder

variable {E O D : Type*} {m o g : ℕ}
  (e : E ≃ Fin m) (p : O ≃ Fin o) (q : D ≃ Fin g)

def order : CodeOrder (Gates.Node E O D) (Gates.Arc E O D) where
  n := 1 + (m + (o + (g+g)))
  m := (o+g) + ((m+m) + (g+g))
  nodes := cat single (cat e (cat p (columns q)))
  arcs := cat (cat p q) (cat (columns e) (columns q))

/-- The index zero is the sink. Nonzero indices are grouped by type. -/
def outputBase (m : ℕ) := 1 + m
def gateBase (m o : ℕ) := 1 + (m + o)
def upperBase (m o g : ℕ) := 1 + m + o + g

def link (off : ℕ) (rev : Bool) (u base M : ℕ) (j : Option ℕ) :=
  match j with
  | none => directed off rev u 0 0
  | some v => directed off rev u (base + v) M

def numbered {D : Type*} {g : ℕ} (q : D ≃ Fin g) (x : Option D) :=
  x.map fun y => (q y).val

/-- The six contiguous sections of one side of the network. -/
def sections (m o g d M off : ℕ) (rev : Bool) (entry : Fin m → Bool → Option ℕ)
    (exit : Fin g → ℕ) (up : Fin g → Option ℕ) : List Edge :=
  let a := outputBase m
  let b := gateBase m o
  let c := upperBase m o g
  (List.ofFn (fun i : Fin o => directed off rev (a+i) 0 d) ++
   List.ofFn (fun i : Fin g => directed off rev (b+i) (c+i) d)) ++
  ((List.ofFn (fun i : Fin m => link off rev (1+i) b M (entry i false)) ++
    List.ofFn (fun i : Fin m => link off rev (1+i) b M (entry i true))) ++
   (List.ofFn (fun i : Fin g => directed off rev (c+i) (a+exit i) M) ++
    List.ofFn (fun i : Fin g => link off rev (c+i) b M (up i))))

@[simp] theorem sink : ((order e p q).nodes Gates.sink).val = 0 := rfl

@[simp] theorem input (x : E) :
    ((order e p q).nodes (Gates.input x)).val = 1 + (e x).val := rfl

@[simp] theorem output (x : O) :
    ((order e p q).nodes (Gates.output x)).val = 1 + (m + (p x).val) := rfl

@[simp] theorem lower (x : D) :
    ((order e p q).nodes (Gates.gate x false)).val = 1 + (m + (o + (q x).val)) := rfl

@[simp] theorem upper (x : D) :
    ((order e p q).nodes (Gates.gate x true)).val = 1 + (m + (o + (g + (q x).val))) := rfl

theorem arcs : (order e p q).arcs = cat (cat p q) (cat (columns e) (columns q)) := rfl

theorem gate_link (off : ℕ) (rev : Bool) (u M : ℕ) (x : Option D) :
    directed off rev u
      ((order e p q).nodes ((x.map fun j => Gates.gate (E := E) (O := O) j false).getD Gates.sink))
      (if (x.map fun j => Gates.gate (E := E) (O := O) j false).isSome then M else 0) =
        link off rev u (gateBase m o) M (numbered q x) := by
  cases x <;> simp [link,gateBase,numbered,Nat.add_assoc]

theorem rows (L : Gates E O D) (d M off : ℕ) (rev : Bool) :
    routingRows (order e p q) (L.network d M) off rev =
      sections m o g d M off rev (fun i b => numbered q (L.entry (e.symm i) b))
        (fun i => p (L.exit (q.symm i))) (fun i => numbered q (L.up (q.symm i))) := by
  change tab (cat (cat p q) (cat (columns e) (columns q))) (fun a =>
    directed off rev ((order e p q).nodes (Gates.fromNode a)) ((order e p q).nodes (L.toNode a))
      (L.capacity d M a)) = _
  simp only [tab_cat,tab_columns,Gates.fromNode,
    Gates.toNode,Gates.capacity,Gates.target,sections]
  simp only [tab,input,output,sink,lower,upper,Equiv.apply_symm_apply,outputBase,
    upperBase,gateBase,Nat.add_assoc,Option.isSome_some,ite_true,Option.getD_some]
  congr 3 <;> apply congrArg List.ofFn <;> funext i <;> exact gate_link e p q off rev _ M _

end GateOrder
end GraphicMI.Ram
