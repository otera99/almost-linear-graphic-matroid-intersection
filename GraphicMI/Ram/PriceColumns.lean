module

public import GraphicMI.Ram.SplitCheckCertified

/-!
# Restoring left and right prices in label order

Residual distances π are nonpositive and the lookup array stores D = -π.
Address 0 denotes a loop on the left, 1 a loop on the right. For every
surviving label the address is two plus the network input vertex index.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceColumns
open WordRAM WordRAM.Sep WordRAM.Std

variable {n m : ℕ} (B s : ℕ) (a idx : Fin m → ℕ) (D : Fin n → ℕ)

def left (i : Fin m) :=
  if idx i = 0 then a i else if idx i = 1 then B else
    a i + (B - (s - (List.ofFn D).getD (idx i - 2) 0) - a i)

def right (i : Fin m) := B + a i - left B s a idx D i

def stage (old new : Fin m → ℕ) (j : ℕ) :=
  (List.ofFn new).take j ++ (List.ofFn old).drop j

@[simp] theorem stage_len (x y : Fin m → ℕ) (j : ℕ) : (stage x y j).length = m := by
  simp [stage]
  omega

@[simp] theorem stage_full (x y : Fin m → ℕ) : stage x y m = List.ofFn y :=
  take_append_drop_eq List.length_ofFn.le List.length_ofFn.le

@[simp] theorem stage_zero (x y : Fin m → ℕ) : stage x y 0 = List.ofFn x := by simp [stage]

theorem stage_get (x y : Fin m → ℕ) (i : ℕ) (hi : i < m) :
    (stage x y i)[i]'(by simpa using hi) = x ⟨i,hi⟩ := by
  change ((List.ofFn y).take i ++ (List.ofFn x).drop i)[i]'(by simp; omega) = _
  rw [List.getElem_append_right (by simp)]
  simp [hi.le]

theorem stage_set (x y : Fin m → ℕ) (i : ℕ) (hi : i < m) :
    (stage x y i).set i (y ⟨i,hi⟩) = stage x y (i+1) := by
  unfold stage
  apply set_take_append_drop (by simpa using hi) (by simp)
  simp

wram_def compute (m,lim,sink,w,p,dist) {
  for i in 0 .. m {
    t := mem[w+i]
    j := mem[p+i]
    if j == 0 {
      l := t
    } else {
      if j == 1 {
        l := lim
      } else {
        l := t + (lim - (sink - mem[dist+(j-2)]) - t)
      }
    }
    mem[w+i] := l
    mem[p+i] := lim+t-l
  }
  return 0
}

def computeSpec : Spec Unit where
  pre _ args := ⨆ (w : ℕ) (p : ℕ) (dist : ℕ),
    ⌜args = [m,B,s,w,p,dist]⌝ *
    Assn.list w (List.ofFn a) * Assn.list p (List.ofFn idx) * Assn.list dist (List.ofFn D)
  post _ args r := ⨆ (w : ℕ) (p : ℕ) (dist : ℕ),
    ⌜args = [m,B,s,w,p,dist] ∧ r = 0⌝ *
    Assn.list w (List.ofFn (left B s a idx D)) *
    Assn.list p (List.ofFn (right B s a idx D))

set_option maxHeartbeats 1400000 in
theorem compute_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2^w)
    (ha : ∀ i, B + a i < 2^w) (hj : ∀ i, idx i < n+2)
    (hp : p.procs[f]? = some compute) :
    Meets w p f ((computeSpec B s a idx D).withCost fun _ _ => 80*m+25) := by
  have hd : (List.ofFn D).length = n := List.length_ofFn
  let u := left B s a idx D
  let v := right B s a idx D
  sep_enter
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[m,B,s,w_1,p_1,dist,i,r.1,r.2.1,r.2.2], i ≤ m, 65*(m-i)+5,
      [Assn.list w_1 (stage a u i),Assn.list p_1 (stage idx v i),Assn.list dist (List.ofFn D)]⟩)
    with ⟨t,j,l⟩
  · let e : Fin m := ⟨i,hhi⟩
    have hl := stage_len a u i
    have hr := stage_len idx v i
    have ha' := ha e
    have hj' := hj e
    have hu := stage_set a u i hhi
    have hv := stage_set idx v i hhi
    change (stage a u i).set i (u e) = _ at hu
    change (stage idx v i).set i (v e) = _ at hv
    iterate 2 sep_step
    have he : t_1 = a e := ht_1.trans (stage_get a u i hhi)
    have hf : j_1 = idx e := hj_1.trans (stage_get idx v i hhi)
    clear ht_1 hj_1
    subst t_1 j_1
    sep_step
    · have h₁ : u e = a e := ite_eq_left hcond
      have h₂ : v e = B + a e - a e := by change _ - u e = _; rw [h₁]
      rw [h₁] at hu
      rw [h₂] at hv
      sep_run
    · sep_step
      · have h₁ : u e = B := by simp [u,left,hcond_1]
        have h₂ : v e = B + a e - B := by change _ - u e = _; rw [h₁]
        rw [h₁] at hu
        rw [h₂] at hv
        sep_run
      · have hi : idx e - 2 < (List.ofFn D).length := by omega
        have h₁ : u e = a e + (B - (s - (List.ofFn D)[idx e - 2]) - a e) := by
          simp only [u,left,hcond,hcond_1,ite_false,List.getD_eq_getElem _ _ hi]
        have h₂ : v e = B + a e - (a e + (B - (s - (List.ofFn D)[idx e - 2]) - a e)) := by
          change _ - u e = _
          rw [h₁]
        rw [h₁] at hu
        rw [h₂] at hv
        sep_run
  · sep_run
    · exact stage_full a u
    · exact stage_full idx v

end GraphicMI.Ram.PriceColumns
