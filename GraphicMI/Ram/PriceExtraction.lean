module

public import GraphicMI.Ram.PricePayload

/-!
# From the residual distance array to the certificate byte layout

The potential array includes the super-source, at an arbitrary index.
It uses nonnegative distance magnitudes. No signed subtraction can
underflow in the price representation B − price.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceColumns
open WordRAM

variable {V W E X Y A U : Type*} {n m : ℕ}

def distances (ι : Option U ≃ Fin n) (π : U → ℤ) (i : Fin n) :=
  (-CostNetwork.withSource π (ι.symm i)).toNat

@[simp] theorem distances_some (ι : Option U ≃ Fin n) (π : U → ℤ) (x : U) :
    distances ι π (ι (some x)) = (-π x).toNat := by
  simp [distances,CostNetwork.withSource]

variable [DecidableEq V] [DecidableEq W]
  (G : LGraph V E) (H : LGraph W E) (f : Fin m ≃ E)
  (M : RoutingNetwork (G.Live H) X A) (ι : Option (X ⊕ Y) ≃ Fin n)
  (π : X ⊕ Y → ℤ) (B : ℕ) (a : E → ℤ)

def address (i : Fin m) :=
  if h : G.Active H (f i) then (ι (some (.inl (M.input ⟨f i,h⟩)))).val + 2
  else if G.src (f i) = G.dst (f i) then 0 else 1

theorem address_lt (i : Fin m) : address G H f M ι i < n+2 := by
  unfold address
  split
  · omega
  · split <;> omega

def sink := ι (some (.inl M.sink))

def first := G.extendPrice H a (PriceSplit.first (G.liveProfit H a) (Coupling.leftPrice M π))

theorem first_bound (ha : ∀ e, (a e).natAbs ≤ B) (e : E) :
    (first G H M π a e).natAbs ≤ B ∧ (a e - first G H M π a e).natAbs ≤ B := by
  have := ha e
  unfold first LGraph.extendPrice
  split
  · unfold PriceSplit.first LGraph.liveProfit
    dsimp only
    omega
  · split <;> omega

theorem left_eq (hp : ∀ v, π v ≤ 0) (ha : ∀ e, (a e).natAbs ≤ B) :
    left B (distances ι π (sink G H M ι)) (SplitCheck.codes f B a)
      (address G H f M ι) (distances ι π) =
    SplitCheck.codes f B (first G H M π a) := by
  funext i
  have h := ha (f i)
  by_cases hact : G.Active H (f i)
  · let v : X ⊕ Y := Sum.inl (M.input ⟨f i,hact⟩)
    have he : address G H f M ι i = (ι (some v)).val + 2 := by simp [address,hact,v]
    have hh : (ι (some v)).val < (List.ofFn (distances ι π)).length := by simp
    have hv := hp v
    have hs := hp (.inl M.sink)
    rw [left,he]
    simp only [Nat.succ_ne_zero, ite_false,
      show (ι (some v)).val + 2 ≠ 1 by omega,Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hh,List.getElem_ofFn,Fin.eta,distances_some,sink,
      SplitCheck.codes,first,LGraph.extendPrice,hact,↓reduceDIte,
      PriceSplit.first,LGraph.liveProfit,Coupling.leftPrice]
    dsimp [v] at hv ⊢
    omega
  · by_cases hloop : G.src (f i) = G.dst (f i) <;>
      simp [left,address,hact,hloop,first,LGraph.extendPrice,SplitCheck.codes]

theorem right_eq (hp : ∀ v, π v ≤ 0) (ha : ∀ e, (a e).natAbs ≤ B) :
    right B (distances ι π (sink G H M ι)) (SplitCheck.codes f B a)
      (address G H f M ι) (distances ι π) =
    SplitCheck.codes f B (fun e => a e - first G H M π a e) := by
  funext i
  rw [right,left_eq G H f M ι π B a hp ha]
  have := ha (f i)
  obtain ⟨h,h'⟩ := first_bound G H M π B a ha (f i)
  dsimp only [SplitCheck.codes]
  omega

def source (F : Finset E) :=
  input B (SplitCheck.codes f B a) (address G H f M ι) (F.map f.symm.toEmbedding)
    (distances ι π) (sink G H M ι)

theorem extract (hp : ∀ v, π v ≤ 0) (ha : ∀ e, (a e).natAbs ≤ B)
    (F : Finset E) (ω : ℕ → Bool) :
    let u := first G H M π a
    let C : Certified E := ⟨F,u,fun e => a e - u e⟩
    let xs := source G H f M ι π B a F
    ∃ t, RunsTo (wordSize 2 xs) prog xs ω (SplitCheck.payload f B C) t ∧ t ≤ 80*m+112 := by
  have h := runs B (SplitCheck.codes f B a) (address G H f M ι) (F.map f.symm.toEmbedding)
    (distances ι π) (sink G H M ι) (address_lt G H f M ι) ω
  dsimp only [result] at h
  rw [left_eq G H f M ι π B a hp ha,right_eq G H f M ι π B a hp ha] at h
  exact h

end GraphicMI.Ram.PriceColumns
