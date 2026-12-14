module

public import GraphicMI.Ram.NormalizeRows

/-! Reinsert discarded loops and write the certificate in original
label order. All three outputs are contiguous and ready to verify. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep WordRAM.Std Restrict

wram_def merge (m,c,B,s,t,sg,sz,mask,src,out) {
  k := 0
  for i in 0 .. m {
    if mem[mask+i] == 1 {
      mem[out+i] := mem[src+k]
      mem[out+m+i] := mem[src+c+k]
      mem[out+m+m+i] := mem[src+c+c+k]
      k := k+1
    } else {
      if mem[s+i] == mem[t+i] {
        mem[out+i] := B+(1-mem[sg+i])*mem[sz+i]-mem[sg+i]*mem[sz+i]
        mem[out+m+i] := B
      } else {
        mem[out+i] := B
        mem[out+m+i] := B+(1-mem[sg+i])*mem[sz+i]-mem[sg+i]*mem[sz+i]
      }
      mem[out+m+m+i] := 0
    }
  }
  return 0
}

variable {n r m w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
  (a : Fin m → ℤ) (C : Certified (Fin (live G H).card)) (B : ℕ)

def mergeSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (sg : ℕ) (sz : ℕ) (mask : ℕ) (src : ℕ) (out : ℕ),
    ⌜args = [m,(live G H).card,B,s,t,sg,sz,mask,src,out]⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.list mask (Restrict.bitmap (live G H)) *
    Assn.list src (SplitCheck.payload (Equiv.refl _) B C) * Assn.free out (3*m)
  post _ args v := ⨆ (s : ℕ) (t : ℕ) (sg : ℕ) (sz : ℕ) (mask : ℕ) (src : ℕ) (out : ℕ),
    ⌜args = [m,(live G H).card,B,s,t,sg,sz,mask,src,out] ∧ v = 0⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list sg (Perturb.signs (-a)) * Assn.list sz (Perturb.mags (-a)) *
    Assn.list mask (Restrict.bitmap (live G H)) *
    Assn.list src (SplitCheck.payload (Equiv.refl _) B C) *
    Assn.list out (SplitCheck.payload (Equiv.refl _) B (restore G H a C))

theorem written (D : Certified (Fin m)) (out : ℕ) :
    Assn.list out ((prices B D.left).take m ++ (List.replicate m 0).drop m) *
    Assn.list (out+m) ((prices B D.right).take m ++ (List.replicate m 0).drop m) *
    Assn.list (out+m+m) ((Restrict.bitmap D.forest).take m ++ (List.replicate m 0).drop m) =
    Assn.list out (SplitCheck.payload (Equiv.refl _) B D) := by
  have he := List.length_replicate (n := m) (a := (0:ℕ))
  rw [payload,take_append_drop_eq (prices_length (B := B) D.left).le he.le,
    take_append_drop_eq (prices_length (B := B) D.right).le he.le,
    take_append_drop_eq (Restrict.bitmap_length D.forest).le he.le]

set_option maxHeartbeats 2600000 in
theorem merge_meets (ha : ∀ i, (a i).natAbs ≤ B) (hw : 1 < 2^w) (hb : 2*B < 2^w)
    (hp : p.procs[f]? = some merge) :
    Meets w p f ((mergeSpec G H a C B).withCost fun _ _ => 150*m+30) := by
  let S := live G H
  let D := restore G H a C
  have hs := src_length G
  have ht := dst_length G
  have hg := Perturb.signs_length (-a)
  have hz := Perturb.mags_length (-a)
  have hm := Restrict.bitmap_length S
  have hl := prices_length (B := B) C.left
  have hr := prices_length (B := B) C.right
  have hf := Restrict.bitmap_length C.forest
  have hl' := prices_length (B := B) D.left
  have hr' := prices_length (B := B) D.right
  have hf' := Restrict.bitmap_length D.forest
  have hrep := List.length_replicate (n := m) (a := (0:ℕ))
  sep_enter ghost
  sep_apply payload (B := B) C src
  sep_apply output_space m out
  sep_step
  sep_for fun i => ⟨[m,S.card,B,s,t,sg,sz,mask,src,out,size S i,i],i ≤ m,140*(m-i)+6,
    [Assn.list s (srcCells G),Assn.list t (dstCells G),Assn.list sg (Perturb.signs (-a)),
      Assn.list sz (Perturb.mags (-a)),Assn.list mask (Restrict.bitmap S),
      Assn.list src (prices B C.left),Assn.list (src+S.card) (prices B C.right),
      Assn.list (src+S.card+S.card) (Restrict.bitmap C.forest),
      Assn.list out ((prices B D.left).take i ++ (List.replicate m 0).drop i),
      Assn.list (out+m) ((prices B D.right).take i ++ (List.replicate m 0).drop i),
      Assn.list (out+m+m) ((Restrict.bitmap D.forest).take i ++ (List.replicate m 0).drop i)]⟩
  · sep_step
    · have he := (bit S i hhi).mp hcond
      have hk : size S i < S.card := rank_lt _ _ he
      have h₁ : size S i < (prices B C.left).length := hk.trans_eq hl.symm
      have h₂ : size S i < (prices B C.right).length := hk.trans_eq hr.symm
      have h₃ : size S i < (Restrict.bitmap C.forest).length := hk.trans_eq hf.symm
      have hsz : size S (i+1) = size S i + 1 := by simp [size,kept_succ S i hhi,he]
      obtain ⟨hx,hy,hb'⟩ := read_live G H a C B hhi he
      sep_run
      · exact set_take_append_drop (by omega) (by omega) hx
      · exact set_take_append_drop (by omega) (by omega) hy
      · exact set_take_append_drop (by omega) (by omega) hb'
    · have he := mt (bit S i hhi).mpr hcond
      have hsz : size S (i+1) = size S i := by simp [size,kept_succ S i hhi,he]
      obtain ⟨h₁,h₂,h₃,hx,hy,hb'⟩ := read_dead G H a C B hhi he ha
      sep_step
      · rw [ite_eq_left hcond_1] at hx hy
        sep_run
        · exact set_take_append_drop (by omega) (by omega) hx
        · exact set_take_append_drop (by omega) (by omega) hy
        · exact set_take_append_drop (by omega) (by omega) hb'
      · rw [ite_eq_right hcond_1] at hx hy
        sep_run
        · exact set_take_append_drop (by omega) (by omega) hx
        · exact set_take_append_drop (by omega) (by omega) hy
        · exact set_take_append_drop (by omega) (by omega) hb'
  · sep_apply (payload (B := B) C src).symm
    sep_apply written B D out
    sep_run

end GraphicMI.Ram.Normalize
