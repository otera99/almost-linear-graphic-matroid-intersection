module

public import GraphicMI.Ram.TrialSetupTape

/-! # A contiguous workspace for trial setup and the writable loop columns -/

@[expose] public section
namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep TrialDraw LGraph

variable {m n N w r j R : ℕ} (a : Fin n → ℤ) (id : Fin m → Fin n)
  (flip : Bool) (X Y : Finset (Fin m)) (v : Ptr) (t : ℕ)

/-- Leave the caller's six input addresses untouched and assign the two
output addresses immediately after the random words. -/
def Ptr.pack (v : Ptr) (m h t : ℕ) : Ptr :=
  {v with mask := v.base+h+t, dst := v.base+h+t+m+m}

def pairSpace (m t : ℕ) := 5*m+t
def splitSpace (m t : ℕ) := 8*m+t

theorem pair_alloc :
    (let z := v.pack m m t
     Assn.free z.base (m+t) * pairInput a id X Y z) =
    input a id v * Assn.list v.src (initial X) * Assn.list v.src' (initial Y) *
      Assn.free v.base (pairSpace m t) := by
  have hs := Assn.free_add' v.base (m+t) (m+m+(m+m))
  rw [show m+t+(m+m+(m+m)) = pairSpace m t by unfold pairSpace; omega,
    Assn.free_add' (v.base+(m+t)) (m+m) (m+m),←Nat.add_assoc,←Nat.add_assoc] at hs
  dsimp only [Ptr.pack,pairInput,input]
  rw [hs]
  ac_rfl

theorem split_alloc :
    (let z := v.pack m (m+m) t
     Assn.free z.base (m+m+t) * splitInput a id X z) =
    input a id v * Assn.list v.src (initial X) * Assn.free v.base (splitSpace m t) := by
  have hs := Assn.free_add' v.base (m+m+t) (m+m+(m+m+m+m))
  rw [show m+m+t+(m+m+(m+m+m+m)) = splitSpace m t by unfold splitSpace; omega,
    Assn.free_add' (v.base+(m+m+t)) (m+m) (m+m+m+m),←Nat.add_assoc,←Nat.add_assoc] at hs
  dsimp only [Ptr.pack,splitInput,input]
  rw [hs]
  ac_rfl

theorem pair_valid (h : v.base+pairSpace m t < 2^w) :
    (v.pack m m t).Valid m w ∧ v.base+m+t < 2^w := by
  dsimp only [Ptr.pack,Ptr.Valid]
  unfold pairSpace at h
  omega

theorem split_valid (h : v.base+splitSpace m t < 2^w) :
    (v.pack m (m+m) t).Valid m w ∧ v.base+(m+m)+t < 2^w := by
  dsimp only [Ptr.pack,Ptr.Valid]
  unfold splitSpace at h
  omega

/-- The three live parts of the loop input are the update indices, the
two writable masks, and the cost buffer(s). The inputs and perturbations
are retained separately. -/
theorem pair_ready (N : ℕ) (ξ : Fin m → Fin R) (us : List ℕ) :
    Assn.list v.base (values ξ ++ us) * pairResult a id flip X Y v N ξ =
    (input a id v * Assn.list v.src (initial X) * Assn.list v.src' (initial Y) *
       Assn.list v.base (values ξ)) *
    (Assn.list (v.base+m) us * Assn.list v.mask (CentroidRoots.bits X).toList *
     Assn.list (v.mask+m) (CentroidRoots.bits Y).toList *
     (negCosts (perturb (scores a id flip) N ξ) (v.first m)).mem) := by
  rw [Assn.list_append, values_length]
  dsimp only [pairResult,masks,initial]
  ac_rfl

theorem split_ready (N : ℕ) (ξ : Fin m ⊕ Fin m → Fin R) (us : List ℕ) :
    let z := perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ
    Assn.list v.base (values (ξ ∘ splitOrder m) ++ us) * splitResult a id flip X v N ξ =
    (input a id v * Assn.list v.src (initial X) * Assn.list v.base (values (ξ ∘ splitOrder m))) *
    (Assn.list (v.base+(m+m)) us * Assn.list v.mask (CentroidRoots.bits X).toList *
     Assn.list (v.mask+m) (CentroidRoots.bits X).toList *
     (negCosts (z ∘ Sum.inl) (v.first m)).mem *
     (negCosts (z ∘ Sum.inr) (v.second m)).mem) := by
  dsimp only [splitResult,masks,initial]
  rw [Assn.list_append, values_length]
  ac_rfl

variable {G : LGraph (Fin r) (Fin m)} {H : LGraph (Fin j) (Fin m)}
  {T U : Finset (Fin m)} (p q : SideAddr) (k l : ℕ)

theorem pair_instance (L : CentroidRoots.Side G T N) (B : CentroidRoots.Side H U N)
    (ξ : Fin m → Fin R) :
    let z := perturb (scores a id flip) N ξ
    let Z := L.pair B
    (Z.net k l z).toInstance Z.order.nodes Z.order.arcs =
      pairInstance (L.buffer p) (B.buffer q) (negCosts z (v.first m)) k l N :=
  L.pair_exact B p q _ k l _

theorem split_instance {s : ScaledState G G} (L : CentroidRoots.Side G s.1.val N)
    (B : CentroidRoots.Side G s.2.val N) (ξ : Fin m ⊕ Fin m → Fin R) :
    let z := perturb (Sum.elim (scores a id flip) (scores a id flip)) N ξ
    let Z := L.split (s := s) B
    (Z.net k l z).toInstance Z.order.nodes Z.order.arcs =
      splitInstance (L.buffer p) (B.buffer q) (negCosts (z ∘ Sum.inl) (v.first m))
        (negCosts (z ∘ Sum.inr) (v.second m)) k l N :=
  L.split_exact (s := s) B p q _ _ k l _

end GraphicMI.Ram.TrialSetup
