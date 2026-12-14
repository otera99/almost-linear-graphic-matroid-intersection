module

public import GraphicMI.Ram.ExchangeScan

/-! Insert all selected edges after removal of the matched outputs. -/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Sep WordRAM.Std Gates Euler MaxFlow.Euler.Indexed

variable {E : Type*} {m w : ℕ} (idx : E ≃ Fin m) (u : Vector Bool m) (sel : E → Bool)

def unionMask := bitList idx (fun e => get idx u e || sel e)

@[simp] theorem unionMask_length : (unionMask idx u sel).length = m := by simp [unionMask]

def merged (i : ℕ) := (unionMask idx u sel).take i ++ (mask idx u).drop i

@[simp] theorem merged_length (i : ℕ) : (merged idx u sel i).length = m := by
  simp [merged]; omega

theorem merged_get {i : ℕ} (hi : i < m) :
    (merged idx u sel i)[i]'(by simp [hi]) = (get idx u (idx.symm ⟨i,hi⟩)).toNat := by
  unfold merged
  erw [List.getElem_append_right (by simp)]
  simp [unionMask,mask,bitList,table,hi.le]

theorem merge_step {i : ℕ} (hi : i < m) :
    let a := (merged idx u sel i)[i]'(by simp [hi])
    let b := (bitList idx sel)[i]'(by simp [hi])
    a+b ≤ 2 ∧ (merged idx u sel i).set i (if 0 < a+b then 1 else 0) = merged idx u sel (i+1) := by
  dsimp only
  rw [merged_get _ _ _ hi]
  have hz : (bitList idx sel)[i]'(by simp [hi]) = (sel (idx.symm ⟨i,hi⟩)).toNat := by
    simp [bitList,table]
  rw [hz]
  refine ⟨?_,set_take_append_drop (by simp [hi]) (by simp) ?_⟩
  · cases get idx u (idx.symm ⟨i,hi⟩) <;> cases sel (idx.symm ⟨i,hi⟩) <;> decide
  · simp only [unionMask,bitList,table,List.getElem_ofFn]
    cases get idx u (idx.symm ⟨i,hi⟩) <;> cases sel (idx.symm ⟨i,hi⟩) <;> decide

wram_def addRows (m,sel,msk) {
  for i in 0 .. m {
    mem[msk+i] := 0 < (mem[msk+i]+mem[sel+i])
  }
  return 0
}

def addSpec : Spec Unit where
  pre _ args := ⨆ (selected : ℕ) (msk : ℕ),
    ⌜args = [m,selected,msk]⌝ * Assn.list selected (bitList idx sel) * Assn.list msk (mask idx u)
  post _ args r := ⨆ (selected : ℕ) (msk : ℕ),
    ⌜args = [m,selected,msk] ∧ r=0⌝ * Assn.list selected (bitList idx sel) *
      Assn.list msk (unionMask idx u sel)

theorem add_meets {p : Program} {j : ℕ} (hp : p.procs[j]? = some addRows) (hw : 2 < 2^w) :
    Meets w p j ((addSpec idx u sel).withCost fun _ _ => 40*m+20) := by
  have hs := bitList_length idx sel
  sep_enter
  sep_for fun i =>
    ⟨[m,selected,msk,i],i ≤ m,30*(m-i)+4,
      [Assn.list selected (bitList idx sel),Assn.list msk (merged idx u sel i)]⟩
  · have hl := merged_length idx u sel i
    obtain ⟨h1,h2⟩ := merge_step idx u sel hhi
    sep_run
  · have hfin : merged idx u sel m = unionMask idx u sel := take_append_drop_eq (by simp) (by simp)
    sep_run

theorem merge_mask (read : E → E × ℕ) :
    unionMask idx (ExchangeMask.scan idx u sel read (indices idx)).1 sel =
      mask idx (ExchangeMask.update idx u sel read).1 := by
  unfold unionMask mask ExchangeMask.update
  dsimp only
  congr 1
  funext x
  simp [MaxFlow.Euler.Indexed.get]

end GraphicMI.Ram.Exchange
