module

public import GraphicMI.Ram.ExchangeChase

/-! Choose a class and a starting pointer for every local edge. -/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Sep WordRAM.Std Gates Euler

variable {V E D O R : Type*} {G : LGraph V E} {N : Gates E O D} {m d w K : ℕ}
  (idx : E ≃ Fin m) (gd : D ≃ Fin d) {H : N.Realization G}
  (f : Arc E O D → ℕ) (active : E → Bool)

def bitList (x : E → Bool) := table idx (fun e => (x e).toNat)

def connector (e : E) := f (.inr (.inl (e,false)))

def entries (N : Gates E O D) (b : Bool) := table idx (fun e => ptr gd (N.entry e b))

def starts (N : Gates E O D) := table idx (fun e => ptr gd (N.entry e (firstSide f e)))

variable [DecidableEq E] {T : Finset E} (L : Layout R H T K) (j : Fin K)

def tags (b : Bool) := table idx fun e =>
  2*L.level (L.region e) + if L.side e b < L.side e (!b) then 0 else 1

def selected (e : E) := active e && decide (L.rowTag f e = j)

wram_def select (m,cls,act,flow,ta,tb,ea,eb,sel,start) {
  for i in 0 .. m {
    if mem[flow+i] {
      mem[sel+i] := mem[act+i]*(mem[ta+i]==cls)
      mem[start+i] := mem[ea+i]
    } else {
      mem[sel+i] := mem[act+i]*(mem[tb+i]==cls)
      mem[start+i] := mem[eb+i]
    }
  }
  return 0
}

def selectSpec : Spec (List ℕ × List ℕ) where
  pre := fun (ss,ps) args => ⨆ (act : ℕ) (flow : ℕ) (ta : ℕ) (tb : ℕ)
      (ea : ℕ) (eb : ℕ) (sel : ℕ) (start : ℕ),
    ⌜args = [m,j.val,act,flow,ta,tb,ea,eb,sel,start] ∧ ss.length=m ∧ ps.length=m⌝ *
      Assn.list act (bitList idx active) * Assn.list flow (table idx (connector f)) *
      Assn.list ta (tags idx L false) * Assn.list tb (tags idx L true) *
      Assn.list ea (entries idx gd N false) * Assn.list eb (entries idx gd N true) *
      Assn.list sel ss * Assn.list start ps
  post := fun _ args r => ⨆ (act : ℕ) (flow : ℕ) (ta : ℕ) (tb : ℕ)
      (ea : ℕ) (eb : ℕ) (sel : ℕ) (start : ℕ),
    ⌜args = [m,j.val,act,flow,ta,tb,ea,eb,sel,start] ∧ r=0⌝ *
      Assn.list act (bitList idx active) * Assn.list flow (table idx (connector f)) *
      Assn.list ta (tags idx L false) * Assn.list tb (tags idx L true) *
      Assn.list ea (entries idx gd N false) * Assn.list eb (entries idx gd N true) *
      Assn.list sel (bitList idx (selected f active L j)) * Assn.list start (starts idx gd f N)

theorem select_row {i : ℕ} (hi : i < m) (b : Bool)
    (h : decide ((table idx (connector f))[i]'(by simp [hi]) = 0) = b) :
    let a := (bitList idx active)[i]'(by simp [bitList,hi])
    let x := (tags idx L b)[i]'(by simp [tags,hi])
    let y := a * (if x = j.val then 1 else 0)
    y ≤ 1 ∧ (bitList idx (selected f active L j))[i]'(by simp [bitList,hi]) = y ∧
      (starts idx gd f N)[i]'(by simp [starts,hi]) =
        (entries idx gd N b)[i]'(by simp [entries,hi]) := by
  let e := idx.symm ⟨i,hi⟩
  have hb : firstSide f e = b := by simpa [table,firstSide,connector,e] using h
  have ht : (tags idx L b)[i]'(by simp [tags,hi]) = (L.rowTag f e).val := by
    simp [tags,table,Layout.rowTag,← hb,e]
  dsimp only
  rw [ht]
  refine ⟨?_,?_,?_⟩
  · simp only [bitList,table,List.getElem_ofFn]
    cases active e <;> split <;> simp_all only [Bool.toNat_false,Bool.toNat_true,e] <;> omega
  · simp only [bitList,table,List.getElem_ofFn,selected,← Fin.ext_iff]
    by_cases ht : L.rowTag f e = j
    · simp [e] at ht ⊢; simp [ht]
    · simp [e] at ht ⊢; simp [ht]
  · simp [starts,entries,table,← hb,e]

set_option maxHeartbeats 1200000 in
theorem select_meets {p : Program} {u : ℕ} (hp : p.procs[u]? = some select)
    (hw : 1 < 2^w) :
    Meets w p u ((selectSpec idx gd f active L j).withCost fun _ _ => 70*m+20) := by
  have ha : (bitList idx active).length = m := table_length _ _
  have hf := table_length idx (connector f)
  have ht (b : Bool) : (tags idx L b).length = m := table_length _ _
  have ht₀ := ht false
  have ht₁ := ht true
  have he (b : Bool) : (entries idx gd N b).length = m := table_length _ _
  have he₀ := he false
  have he₁ := he true
  have hs : (bitList idx (selected f active L j)).length = m := table_length _ _
  have hx : (starts idx gd f N).length = m := table_length _ _
  sep_enter ⟨ss,ps⟩
  sep_for fun i =>
    ⟨[m,j.val,act,flow,ta,tb,ea,eb,sel,start,i],i ≤ m,60*(m-i)+4,
      [Assn.list act (bitList idx active),Assn.list flow (table idx (connector f)),
       Assn.list ta (tags idx L false),Assn.list tb (tags idx L true),
       Assn.list ea (entries idx gd N false),Assn.list eb (entries idx gd N true),
       Assn.list sel ((bitList idx (selected f active L j)).take i ++ ss.drop i),
       Assn.list start ((starts idx gd f N).take i ++ ps.drop i)]⟩
  · sep_step
    · obtain ⟨hy,h1,h2⟩ := select_row idx gd f active L j hhi false (by simp; omega)
      sep_run
      · exact set_take_append_drop (by omega) (by omega) h1
      · exact set_take_append_drop (by omega) (by omega) h2
    · obtain ⟨hy,h1,h2⟩ := select_row idx gd f active L j hhi true (by simp; omega)
      sep_run
      · exact set_take_append_drop (by omega) (by omega) h1
      · exact set_take_append_drop (by omega) (by omega) h2
  · sep_run
    · exact take_append_drop_eq hs.le (by omega)
    · exact take_append_drop_eq hx.le (by omega)

end GraphicMI.Ram.Exchange
