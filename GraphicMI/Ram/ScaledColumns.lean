module

public import GraphicMI.Ram.ExchangeProgram
public import GraphicMI.Ram.ScaledSelector
public import GraphicMI.Ram.FlowSegments

/-! Reuse the connector, exit and active columns of the sampled closed flow in place. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledExchange

open WordRAM WordRAM.Sep Gates IndexOrder MaxFlow.Euler.Indexed

variable {V E D O R : Type*} {G : LGraph V E} {N : Gates E O D} {m o g K r : ℕ}
  (idx : E ≃ Fin m) (od : O ≃ Fin o) (gd : D ≃ Fin g) {H : N.Realization G}
  (f : Arc E O D → ℕ) (active : E → Bool)

def size (m o g : ℕ) := 1+(m+(o+(g+g)))
def count (m o g : ℕ) := (o+g)+((m+m)+(g+g))+m
def space (m o g : ℕ) := size m o g + 3*count m o g

def nodeId : Node E O D ≃ Fin (size m o g) := (GateOrder.order idx od gd).nodes

def arcId : Arc E O D ⊕ E ≃ Fin (count m o g) :=
  cat (GateOrder.order idx od gd).arcs idx

def closed : Arc E O D ⊕ E → ℕ :=
  Sum.elim f fun e => if active e then 1 else 0

def loads (x : Arc E O D ⊕ E → ℕ) := Euler.table (arcId idx od gd) x

def sample (N : Gates E O D) (i : Fin (2^r)) :=
  let ea := arcId idx od gd
  let net := N.network 1 0
  get ea (MaxFlow.Euler.Indexed.sample (nodeId idx od gd) ea net.closeTail net.closeHead
    r (closed f active) i)

def side (x : Arc E O D ⊕ E → ℕ) (a : Arc E O D) := x (.inl a)
def bits (x : Arc E O D ⊕ E → ℕ) (e : E) := decide (x (.inr e) = 1)

theorem sample_bits (N : Gates E O D) (i : Fin (2^r)) (e : E) :
    sample idx od gd f active N i (.inr e) ≤ 1 := by
  let ev := nodeId idx od gd
  let ea := arcId idx od gd
  let net := N.network 1 0
  have h (a : Arc E O D ⊕ E) (j : ℕ) :
      (Euler.iter ev ea net.closeTail net.closeHead (closed f active) i j).1 a ≤
        closed f active a := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Euler.iter_next]
      exact (Euler.halve_le _ _ _ _ _ _ _).trans ih
  have ht := h (.inr e) r
  rw [Euler.iter_eq] at ht
  exact ht.trans (by simp [closed]; split <;> decide)

@[simp] theorem loads_length (x : Arc E O D ⊕ E → ℕ) :
    (loads idx od gd x).length = count m o g := Euler.table_length _ _

def skipData (x : Arc E O D ⊕ E → ℕ) (b : ℕ) :=
  Assn.list b (Euler.table od (fun a => side x (.inl (.inl a)))) *
  Assn.list (b+o) (Euler.table gd (fun a => side x (.inl (.inr a)))) *
  Assn.list (b+o+g+m) (Euler.table idx (fun a => side x (.inr (.inl (a,true))))) *
  Assn.list (b+o+g+m+m+g) (Euler.table gd (fun a => side x (.inr (.inr (a,true)))))

theorem parts (x : Arc E O D ⊕ E → ℕ) (hx : ∀ e, x (.inr e) ≤ 1) (b : ℕ) :
    Assn.list b (loads idx od gd x) =
      skipData idx od gd x b * Assn.list (b+o+g) (Euler.table idx (Exchange.connector (side x))) *
      Assn.list (b+o+g+m+m) (Euler.table gd (Exchange.exitFlow (side x))) *
      Assn.list (b+o+g+m+m+g+g) (Exchange.bitList idx (bits x)) := by
  have htail : IndexOrder.tab idx (fun e => x (.inr e)) = Exchange.bitList idx (bits x) := by
    unfold IndexOrder.tab Exchange.bitList Euler.table
    apply congrArg List.ofFn
    funext i
    have h := hx (idx.symm i)
    unfold bits
    by_cases he : x (.inr (idx.symm i)) = 1 <;> simp [he]; omega
  have hg : loads idx od gd x =
      IndexOrder.tab (GateOrder.order idx od gd).arcs (side x) ++ IndexOrder.tab idx (fun e => x (.inr e)) :=
    tab_cat _ _ x
  rw [hg,htail,gate_values]
  simp only [Assn.list_append,List.length_append,Euler.table_length,← Nat.add_assoc,
    skipData]
  ac_rfl

theorem workspace (m o g tmp : ℕ) :
    Assn.free tmp (space m o g) =
    Euler.workspace (size m o g) (count m o g) tmp (tmp+size m o g)
      (tmp+size m o g+2*count m o g) := by
  rw [space,show 3*count m o g = 2*count m o g + count m o g by omega,
    Assn.free_add,Assn.free_add,Euler.workspace,mul_assoc]
  rfl

theorem work_pair (m o g tmp : ℕ) :
    Assn.free tmp (space m o g) =
      Assn.list tmp (List.replicate m 0) * Assn.list (tmp+m) (List.replicate m 0) *
      Assn.free (tmp+m+m) (space m o g - (m+m)) := by
  conv_lhs => rw [show space m o g = m+(m+(space m o g-(m+m))) by unfold space count; omega]
  rw [Assn.free_add,Assn.free_add,mul_assoc]

variable [DecidableEq E] {T : Finset E} (L : Layout R H T K)

def fixed (ta tb ea eb up out : ℕ) :=
  Assn.list ta (Exchange.tags idx L false) * Assn.list tb (Exchange.tags idx L true) *
  Assn.list ea (Exchange.entries idx gd N false) * Assn.list eb (Exchange.entries idx gd N true) *
  Assn.list up (Exchange.parent gd N) * Assn.list out (Exchange.labels idx gd H)

theorem split (x : Arc E O D ⊕ E → ℕ) (hx : ∀ e, x (.inr e) ≤ 1)
    (b ta tb ea eb up out : ℕ) :
    Assn.list b (loads idx od gd x) * fixed idx gd L ta tb ea eb up out =
      Exchange.data idx gd (side x) (bits x) L (b+o+g+m+m+g+g) (b+o+g) ta tb ea eb
        (b+o+g+m+m) up out * skipData idx od gd x b := by
  rw [parts idx od gd x hx,fixed,Exchange.data]
  ac_rfl

end GraphicMI.Ram.ScaledExchange
