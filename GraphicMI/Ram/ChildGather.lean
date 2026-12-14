module

public import GraphicMI.Ram.RestrictOrder

/-! # Stable restriction of an arbitrary column with a preserved bitmap -/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep WordRAM.Std Restrict

wram_def gather (m,src,mask,out) {
  k := 0
  for i in 0 .. m {
    if mem[mask+i] == 1 {
      mem[out+k] := mem[src+i]
      k := k+1
    }
  }
  return k
}

variable {w f m : ℕ} {p : Program} (S : Finset (Fin m)) (g : Fin m → ℕ)

def data := List.ofFn g
def filtered := List.ofFn (fun i => g (index S i))

@[simp] theorem data_length : (data g).length = m := List.length_ofFn
@[simp] theorem filtered_length : (filtered S g).length = S.card := List.length_ofFn

def spec : Spec ℕ where
  pre t args := ⨆ (src : ℕ) (mask : ℕ) (z : ℕ),
    ⌜args = [m,src,mask,z] ∧ m ≤ t⌝ * Assn.list src (data g) *
      Assn.list mask (bitmap S) * Assn.free z t
  post t args k := ⨆ (src : ℕ) (mask : ℕ) (z : ℕ),
    ⌜args = [m,src,mask,z] ∧ k = S.card⌝ * Assn.list src (data g) *
      Assn.list mask (bitmap S) * Assn.list z (filtered S g) * Assn.free (z+S.card) (t-S.card)

theorem split_free (z t : ℕ) (h : m ≤ t) :
    Assn.free z t = Assn.list z (List.replicate m 0) * Assn.free (z+m) (t-m) := by
  simpa [Nat.add_sub_of_le h] using Assn.free_add z m (t-m)

theorem finish_free (z t : ℕ) (h : m ≤ t) :
    Assn.list z (buf S g (List.replicate m 0) m) * Assn.free (z+m) (t-m) =
      Assn.list z (filtered S g) * Assn.free (z+S.card) (t-S.card) := by
  have hc : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  rw [buf_full,Assn.list_append,List.drop_replicate,List.length_ofFn,
    show z+m=z+S.card+(m-S.card) by omega, mul_assoc, ←Assn.free_add,
    show m-S.card+(t-m)=t-S.card by omega]
  rfl

set_option maxHeartbeats 1100000 in
theorem gather_meets (hw : 1 < 2^w) (hp : p.procs[f]? = some gather) :
    Meets w p f ((spec S g).withCost fun _ _ => 60*m+20) := by
  have hsrc := data_length g
  have hmask := bitmap_length S
  have hr := List.length_replicate (n := m) (a := (0:ℕ))
  sep_enter t with ht
  sep_apply split_free z t ht
  sep_step
  sep_for fun i => ⟨[m,src,mask,z,size S i,i], i ≤ m, 46*(m-i)+5,
    [Assn.list src (data g), Assn.list mask (bitmap S),
     Assn.list z (buf S g (List.replicate m 0) i), Assn.free (z+m) (t-m)]⟩
  · have hu := buf_length S g (List.replicate m 0) hr i hhi.le
    have hk := size_le S i
    sep_step
    · have he := (bit S i hhi).mp hcond
      have hsz : size S (i+1) = size S i + 1 := by simp [size, kept_succ S i hhi, he]
      sep_run
      simpa [data] using buf_write S g (List.replicate m 0) hr i hhi he
    · have hn := mt (bit S i hhi).mpr hcond
      have hsz : size S (i+1) = size S i := by simp [size, kept_succ S i hhi, hn]
      sep_run
      simp [buf, kept_succ S i hhi, hn, hsz]
  · sep_apply finish_free S g z t ht
    sep_run

end GraphicMI.Ram.Child
