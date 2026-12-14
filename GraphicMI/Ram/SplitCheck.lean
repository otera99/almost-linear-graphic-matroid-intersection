module

public import GraphicMI.Ram.SplitCheckRuns

/-!
# Remark 32, checking signed prices from a raw certificate

The graph and original signed objective are trusted inputs. No shape
or numerical assumptions are imposed on the certificate to establish
soundness and completeness. Width bounds are stated separately.
-/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM

variable {n r m d : ℕ} {V W E : Type*}
  {G : LGraph V E} {H : LGraph W E}
  {L : LGraph (Fin n) (Fin m)} {R : LGraph (Fin r) (Fin m)}
  {v : Fin n ↪ V} {w : Fin r ↪ W} (f : Fin m ≃ E)
  (B : ℕ) (a : E → ℤ)

def codes (i : Fin m) := ((B : ℤ) - a (f i)).toNat
def decode (x : Fin m → ℕ) (e : E) : ℤ := (B : ℤ) - x (f.symm e)
def indicator (S : Finset (Fin m)) (i : Fin m) : ℕ := if i ∈ S then 1 else 0
def certificate (S : Finset (Fin m)) (u z : E → ℤ) :=
  fields (codes f B u) (codes f B z) (indicator S)

theorem code_eq (ha : ∀ e, a e ≤ (B : ℤ)) (i : Fin m) :
    a (f i) = (B : ℤ) - codes f B a i := by
  unfold codes
  have := ha (f i)
  omega

theorem codes_decode (x : Fin m → ℕ) : codes f B (decode f B x) = x := by
  funext i
  simp [codes,decode]

theorem support_indicator (S : Finset (Fin m)) : support (indicator S) = S := by
  ext i
  simp [support,indicator]

theorem ok_iff (ha : ∀ e, a e ≤ (B : ℤ)) (S : Finset (Fin m))
    (u z : E → ℤ) (hu : ∀ e, u e ≤ (B : ℤ)) (hz : ∀ e, z e ≤ (B : ℤ)) :
    ok B (codes f B a) (codes f B u) (codes f B z) (indicator S) m ↔
      ∀ e, u e + z e = a e := by
  have he (i : Fin m) :
      codes f B u i + codes f B z i = codes f B a i + B ↔ u (f i) + z (f i) = a (f i) := by
    have := code_eq f B a ha i
    have := code_eq f B u hu i
    have := code_eq f B z hz i
    omega
  constructor
  · intro h e
    obtain ⟨i,rfl⟩ := f.surjective e
    exact (he i).mp (h i i.isLt).2
  · intro h i _
    exact ⟨by unfold indicator; split <;> decide, (he i).mpr (h _)⟩

variable [DecidableEq E] (hL : Presents G L v f.toEmbedding) (hR : Presents H R w f.toEmbedding)
  (ha : ∀ e, a e ≤ (B : ℤ))

include hL hR ha in
theorem accepts_certificate (S : Finset (Fin m)) (u z : E → ℤ)
    (hu : ∀ e, u e ≤ (B : ℤ)) (hz : ∀ e, z e ≤ (B : ℤ)) :
    accepts L R B (codes f B a) (certificate f B S u z) ↔
      PriceSplit G.Forest H.Forest a (S.map f.toEmbedding) u z := by
  rw [certificate,accepts_fields,valid,support_indicator,ok_iff f B a ha S u z hu hz,
    match_iff _ _ _ _ hL u (code_eq f B u hu),match_iff _ _ _ _ hR z (code_eq f B z hz)]
  constructor
  · rintro ⟨hs,⟨hl,hu⟩,hr,hz⟩
    exact ⟨hl,hr,hs,hu,hz⟩
  · exact fun h => ⟨h.sum,⟨h.left,h.maxLeft⟩,h.right,h.maxRight⟩

include hL hR ha in
theorem accepts_iff (raw : List ℕ) :
    accepts L R B (codes f B a) raw ↔
      ∃ S u z, raw = certificate f B S u z ∧ (∀ e, u e ≤ (B : ℤ)) ∧
        (∀ e, z e ≤ (B : ℤ)) ∧ PriceSplit G.Forest H.Forest a (S.map f.toEmbedding) u z := by
  constructor
  · rintro ⟨x,y,b,rfl,h⟩
    have hu : ∀ e, decode f B x e ≤ (B : ℤ) := by intro e; unfold decode; omega
    have hz : ∀ e, decode f B y e ≤ (B : ℤ) := by intro e; unfold decode; omega
    have he : fields x y b = certificate f B (support b) (decode f B x) (decode f B y) := by
      rw [certificate,codes_decode,codes_decode,fields,fields]
      exact congrArg (_ ++ ·) (support_eq B _ x y b h.1)
    refine ⟨_,_,_,he,hu,hz,(accepts_certificate f B a hL hR ha _ _ _ hu hz).mp ?_⟩
    rw [← he,accepts_fields]
    exact h
  · rintro ⟨S,u,z,rfl,hu,hz,h⟩
    exact (accepts_certificate f B a hL hR ha S u z hu hz).mpr h

include hL hR ha in
theorem correct (hn : n ≤ 2*m) (hr : r ≤ 2*m) (raw : List ℕ) (ω : ℕ → Bool) :
    let xs := input L R B (codes f B a) raw
    ∃ q t, RunsTo (wordSize 4 xs) prog xs ω [q] t ∧
      t ≤ 13000 * (m+1) * (Nat.log 2 (m+2)+1) ∧ q ≤ 1 ∧
      (q = 1 ↔ ∃ S u z, raw = certificate f B S u z ∧ (∀ e, u e ≤ (B : ℤ)) ∧
        (∀ e, z e ≤ (B : ℤ)) ∧ PriceSplit G.Forest H.Forest a (S.map f.toEmbedding) u z) := by
  obtain ⟨t,h,k⟩ := runs L R B (codes f B a) raw hn hr ω
  exact ⟨_,t,h,k,bit_le _,bit_eq.trans (accepts_iff f B a hL hR ha raw)⟩

omit [DecidableEq E] in
theorem codes_bound (ha : ∀ e, (a e).natAbs ≤ B) (i : Fin m) : codes f B a i ≤ 2*B := by
  have := ha (f i)
  unfold codes
  omega

omit [DecidableEq E] in
theorem width (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hB : B ≤ (m+2)^d)
    (ha : ∀ e, (a e).natAbs ≤ B) (S : Finset (Fin m)) (u z : E → ℤ)
    (hu : ∀ e, (u e).natAbs ≤ B) (hz : ∀ e, (z e).natAbs ≤ B) :
    let xs := input L R B (codes f B a) (certificate f B S u z)
    wordSize 4 xs ≤ 4 * ((d+4)*(Nat.log 2 (m+2)+1)+1) := by
  apply bits L R B _ _ hn hr hB
  · exact fun i => (codes_bound f B a ha i).trans (Nat.mul_le_mul_left _ hB)
  · rw [certificate,fields_length]
  · intro z' h
    simp [certificate,fields] at h
    rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (codes_bound f B u hu i).trans (Nat.mul_le_mul_left _ hB)
    · exact (codes_bound f B z hz i).trans (Nat.mul_le_mul_left _ hB)
    · have hd : 1 ≤ (m+2)^d := Nat.one_le_pow d _ (by omega)
      unfold indicator
      split <;> omega

include hL hR in
theorem verify (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hB : B ≤ (m+2)^d)
    (hab : ∀ e, (a e).natAbs ≤ B) (F : Finset E) (u z : E → ℤ)
    (hu : ∀ e, (u e).natAbs ≤ B) (hz : ∀ e, (z e).natAbs ≤ B) (ω : ℕ → Bool) :
    let raw := certificate f B (F.map f.symm.toEmbedding) u z
    let xs := input L R B (codes f B a) raw
    wordSize 4 xs ≤ 4 * ((d+4)*(Nat.log 2 (m+2)+1)+1) ∧
    ∃ q t, RunsTo (wordSize 4 xs) prog xs ω [q] t ∧
      t ≤ 13000 * (m+1) * (Nat.log 2 (m+2)+1) ∧ q ≤ 1 ∧
      (q = 1 ↔ PriceSplit G.Forest H.Forest a F u z) := by
  let S := F.map f.symm.toEmbedding
  have hS : S.map f.toEmbedding = F := by ext e; simp [S]
  have he := accepts_certificate f B a hL hR (fun e => by have := hab e; omega)
    S u z (fun e => by have := hu e; omega) (fun e => by have := hz e; omega)
  rw [hS] at he
  obtain ⟨t,h,k⟩ := runs L R B (codes f B a) (certificate f B S u z) hn hr ω
  exact ⟨width f B a hn hr hB hab S u z hu hz,_,t,h,k,bit_le _,bit_eq.trans he⟩

end GraphicMI.Ram.SplitCheck
