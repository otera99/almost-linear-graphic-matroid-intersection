module

public import GraphicMI.Ram.PriceAttempt

/-! Publish the certificate at a fixed address only on success. A
rejected trial leaves the caller's output buffer zeroed. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep WordRAM.Std CentroidRoots

wram_def publish (copyP : ℕ) (n,r,m,H,base,tmp,out) {
  v := mem[base]
  mem[tmp] := v
  c := H*n
  d := H*r
  x := base+1+(3*c+(3*n+8*m+12*c))+(3*d+(3*r+8*m+12*d))
  u := (m+H*m+1)*512
  src := x+2+u+u+u+u+u
  if v == 1 { z := copyP(src,out,3*m) }
  return 0
}

def status {α : Type*} (result : Option α) : ℕ :=
  match result with
  | some _ => 1
  | none => 0

def buffer {m : ℕ} (B : ℕ) (result : Option (Certified (Fin m))) : List ℕ :=
  match result with
  | some cert => SplitCheck.payload (Equiv.refl _) B cert
  | none => List.replicate (3*m) 0

variable {n r m N W : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (B : ℕ) (cert : Certified (Fin m))

noncomputable def accept :=
  SplitCheck.bit (G.Forest cert.forest ∧ H.Forest cert.forest)

noncomputable def guarded :=
  if accept G H cert = 1 then some cert else none

def publishCost (m : ℕ) := 51*m+220

noncomputable def publishSpec (N W : ℕ) : Spec Unit where
  pre _ args := ⨆ (base : ℕ) (tmp : ℕ) (out : ℕ),
    ⌜args = [n,r,m,levels N,base,tmp,out] ∧ output n r m N base+3*m < 2^W⌝ *
    (base ↦ accept G H cert) * (tmp ↦ 0) *
    Assn.list (output n r m N base) (SplitCheck.payload (Equiv.refl _) B cert) *
    Assn.free out (3*m)
  post _ args v := ⨆ (base : ℕ) (tmp : ℕ) (out : ℕ),
    ⌜args = [n,r,m,levels N,base,tmp,out] ∧ v = 0⌝ *
    (tmp ↦ status (guarded G H cert)) * Assn.list out (buffer B (guarded G H cert))

theorem length : (SplitCheck.payload (Equiv.refl _) B cert).length = 3*m := by
  simp only [SplitCheck.payload,SplitCheck.certificate,SplitCheck.fields,
    List.length_append,List.length_ofFn]
  omega

theorem output_eq (n r m N base : ℕ) :
    output n r m N base =
      base+1+(3*(levels N*n)+(3*n+8*m+12*(levels N*n)))+
      (3*(levels N*r)+(3*r+8*m+12*(levels N*r)))+2+
      (m+levels N*m+1)*512+(m+levels N*m+1)*512+
      (m+levels N*m+1)*512+(m+levels N*m+1)*512+(m+levels N*m+1)*512 := by
  rw [output,payloadAddr,ForestRound.next_eq,Project.pad]

set_option maxHeartbeats 1800000 in
theorem publish_meets {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (publish copyP)) (hc : p.procs[copyP]? = some copy) :
    Meets W p f ((publishSpec G H B cert N W).withCost fun _ _ => publishCost m) := by
  have hcopy := copy_meets (w := W) hc
  have hlen := length B cert
  have hb : accept G H cert ≤ 1 := SplitCheck.bit_le _
  sep_enter u with hout
  have he := output_eq n r m N base
  have hw : 512 < 2^W := by omega
  unfold publishCost
  rw [he] at hout ⊢
  unfold Assn.free
  iterate 7 sep_step
  subst_vars
  sep_step
  · have hs : status (guarded G H cert) = 1 := by simp [guarded,hcond,status]
    have hf : buffer B (guarded G H cert) = SplitCheck.payload (Equiv.refl _) B cert := by
      simp [guarded,hcond,buffer]
    sep_step from (SplitCheck.payload (Equiv.refl _) B cert,List.replicate (3*m) 0)
    sep_apply (congrArg (Assn.list out) hf).symm
    sep_run
  · have hz : accept G H cert = 0 := by omega
    have hs : status (guarded G H cert) = 0 := by simp [guarded,hcond,status]
    have hf : buffer B (guarded G H cert) = List.replicate (3*m) 0 := by
      simp [guarded,hcond,buffer]
    sep_apply (congrArg (Assn.list out) hf).symm
    sep_run

end GraphicMI.Ram.PriceLink
