module

public import GraphicMI.Ram.Perturb
public import GraphicMI.Ram.Rank

/-!
# From integer rank words to the unperturbed signed score columns

For real weights the code zero means a negative label, scored -1.
For real minimum cost the order reversal has already been done by the
comparison algorithm. Its strictly positive scores can be used directly.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb
open WordRAM WordRAM.Sep WordRAM.Std

wram_def decodeRank (n, src, weight, sg, sz) {
  for i in 0 .. n {
    x := mem[src+i]
    s := (x == 0)*weight
    mem[sg+i] := s
    mem[sz+i] := x+s
  }
  return 0
}

variable {m n w N b : ℕ} (a : Fin n → ℤ) (xs : List ℕ) (weight : Bool)

def Encodes : Prop :=
  xs.length = n ∧ ∀ i : Fin n,
    (if weight then Rank.decode (xs.getD i.val 0) else (xs.getD i.val 0:ℤ)) = a i

theorem decode_words {x : ℕ} {z : ℤ}
    (h : (if weight then Rank.decode x else (x:ℤ)) = z) :
    let s := (if x = 0 then 1 else 0) * weight.toNat
    s = sign z ∧ x+s = z.natAbs ∧ s ≤ 1 := by
  subst z
  cases weight <;> by_cases hx : x = 0 <;> simp [Rank.decode,sign,hx]

def decodeSpec : Spec (List ℕ × List ℕ) where
  pre := fun (ss,ms) args => ⨆ (src : ℕ) (sg : ℕ) (sz : ℕ),
    ⌜args = [n,src,weight.toNat,sg,sz] ∧ ss.length=n ∧ ms.length=n⌝ *
      Assn.list src xs * Assn.list sg ss * Assn.list sz ms
  post := fun _ args r => ⨆ (src : ℕ) (sg : ℕ) (sz : ℕ),
    ⌜args = [n,src,weight.toNat,sg,sz] ∧ r=0⌝ *
      Assn.list src xs * Assn.list sg (signs a) * Assn.list sz (mags a)

theorem decodeRank_meets {p : Program} {f : ℕ} (hp : p.procs[f]? = some decodeRank)
    (he : Encodes a xs weight) (hw : 1 < 2^w) (ha : ∀ j, (a j).natAbs < 2^w) :
    Meets w p f ((decodeSpec a xs weight).withCost fun _ _ => 60*n+20) := by
  have hs := signs_length a
  have hm := mags_length a
  have hl := he.1
  sep_enter ⟨ss,ms⟩
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[n,src,weight.toNat,sg,sz,i,t.1,t.2], i ≤ n, 50*(n-i)+4,
      [Assn.list src xs,Assn.list sg ((signs a).take i ++ ss.drop i),
       Assn.list sz ((mags a).take i ++ ms.drop i)]⟩) with ⟨x₀,s₀⟩
  · have hx := he.2 ⟨i,hhi⟩
    simp only [List.getD_eq_getElem _ _ (show i < xs.length by omega)] at hx
    obtain ⟨hsg,hsz,hbit⟩ := decode_words weight hx
    have hv := ha ⟨i,hhi⟩
    sep_run
    · apply set_take_append_drop (by omega) (by omega)
      subst_vars
      simpa only [signs,List.getElem_ofFn] using hsg.symm
    · apply set_take_append_drop (by omega) (by omega)
      subst_vars
      simpa only [mags,List.getElem_ofFn] using hsz.symm
  · sep_run
    · exact take_append_drop_eq hs.le h.le
    · exact take_append_drop_eq hm.le h_1.le

variable {E : Type*} [Fintype E] (f : Fin n ≃ E) (u : E → ℝ) (ω : ℕ → Bool)

theorem weight_encodes :
    ∃ xs, Rank.Computes (Rank.weights f u) n ω xs ∧ Encodes (weightScore u ∘ f) xs true := by
  obtain ⟨out,hc,hl,he⟩ := Rank.weight_scores f u ω
  exact ⟨out,hc,hl,fun i => (he i).1⟩

theorem cost_encodes :
    ∃ xs, Rank.Computes (Rank.costs f u) n ω xs ∧ Encodes (costScore u ∘ f) xs false := by
  obtain ⟨out,hc,hl,he⟩ := Rank.cost_scores f u ω
  exact ⟨out,hc,hl,he⟩

end GraphicMI.Ram.Perturb
