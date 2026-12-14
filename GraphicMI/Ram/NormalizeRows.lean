module

public import GraphicMI.Ram.NormalizeRestore

/-! Three certificate columns in the exact format of the standalone
verifier. A word B - x represents a signed price x. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep SplitCheck Restrict

variable {n r m B : ℕ}

def prices (B : ℕ) (x : Fin m → ℤ) := List.ofFn fun i => ((B : ℤ)-x i).toNat

@[simp] theorem prices_length (x : Fin m → ℤ) : (prices B x).length = m := List.length_ofFn

theorem payload (C : Certified (Fin m)) (x : ℕ) :
    Assn.list x (SplitCheck.payload (Equiv.refl _) B C) =
      Assn.list x (prices B C.left) * Assn.list (x+m) (prices B C.right) *
      Assn.list (x+m+m) (Restrict.bitmap C.forest) := by
  have he : C.forest.map (Equiv.refl (Fin m)).symm.toEmbedding = C.forest := by
    ext
    simp
  rw [SplitCheck.payload,he,SplitCheck.certificate,SplitCheck.fields,
    Assn.list_append,Assn.list_append,List.length_append,List.length_ofFn,List.length_ofFn,← Nat.add_assoc]
  rfl

theorem output_space (m x : ℕ) :
    Assn.free x (3*m) = Assn.list x (List.replicate m 0) *
      Assn.list (x+m) (List.replicate m 0) * Assn.list (x+m+m) (List.replicate m 0) := by
  rw [show 3*m=m+(m+m) by omega,Assn.free_add',Assn.free_add' (x+m),mul_assoc]
  rfl

variable (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)
  (C : Certified (Fin (live G H).card)) (B : ℕ)

theorem read_live {i : ℕ} (hi : i < m) (he : (⟨i,hi⟩ : Fin m) ∈ live G H) :
    let k := size (live G H) i
    let D := restore G H a C
    have hk : k < (live G H).card := rank_lt _ _ he
    (prices B D.left)[i]'(by simp [hi]) = (prices B C.left)[k]'(by simp [hk]) ∧
    (prices B D.right)[i]'(by simp [hi]) = (prices B C.right)[k]'(by simp [hk]) ∧
    (Restrict.bitmap D.forest)[i]'(by simp [hi]) = (Restrict.bitmap C.forest)[k]'(by simp [hk]) := by
  let e := (⟨i,hi⟩ : Fin m)
  have hb : e ∈ (restore G H a C).forest ↔ place _ e he ∈ C.forest := by
    simpa only [index_place] using (restore_kept G H a C (place _ e he)).2.2
  simp only [Restrict.bitmap,prices,List.getElem_ofFn]
  dsimp only [e,place] at hb
  simp only [hb]
  simp only [restore,dite_eq_left he,place,and_self]

theorem read_dead {i : ℕ} (hi : i < m) (he : (⟨i,hi⟩ : Fin m) ∉ live G H)
    (ha : ∀ i, (a i).natAbs ≤ B) :
    let s := (Perturb.signs (-a))[i]'(by simp [hi])
    let v := (Perturb.mags (-a))[i]'(by simp [hi])
    let q := B+(1-s)*v-s*v
    let lp := (srcCells G)[i]'(by simp [hi]) = (dstCells G)[i]'(by simp [hi])
    let D := restore G H a C
    s ≤ 1 ∧ s*v ≤ B ∧ (1-s)*v ≤ B ∧
      (prices B D.left)[i]'(by simp [hi]) = (if lp then q else B) ∧
      (prices B D.right)[i]'(by simp [hi]) = (if lp then B else q) ∧
      (Restrict.bitmap D.forest)[i]'(by simp [hi]) = 0 := by
  let e := (⟨i,hi⟩ : Fin m)
  have hb : e ∉ (restore G H a C).forest := by
    intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hm
    have heq : e ∈ live G H := hj ▸ in_set _ j
    exact he heq
  simp only [Restrict.bitmap,prices,List.getElem_ofFn]
  rw [ite_eq_right hb]
  have hh := ha e
  simp only [Perturb.signs,Perturb.mags,Perturb.sign,Pi.neg_apply,srcCells,dstCells,
    List.getElem_ofFn,restore,dite_eq_right he,←Fin.ext_iff]
  dsimp only [e] at hh
  split <;> simp only [Nat.sub_self,one_mul,zero_mul,Nat.sub_zero,Nat.add_zero] <;> split
  all_goals simp only [Int.natAbs_neg,and_true]
  all_goals omega

end GraphicMI.Ram.Normalize
