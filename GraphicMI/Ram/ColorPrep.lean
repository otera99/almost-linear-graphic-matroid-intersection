module

public import GraphicMI.Ram.ColorAdj

/-! Outgoing arc lists in RAM. -/

@[expose] public section
namespace GraphicMI.Ram.Flood
open WordRAM WordRAM.Sep

variable {n m w f : ℕ} (src : Fin m → Fin n)

def column := List.ofFn (fun i => (src i).val)

@[simp] theorem column_length : (column src).length = m := List.length_ofFn
@[simp] theorem column_get (i : Fin m) :
    (column src)[i.val]'(by simp) = (src i).val := by simp [column]

wram_def prepare (m,a,head,link) {
  for i in 0 .. m {
    x := mem[a+i]
    mem[link+i] := mem[head+x]
    mem[head+x] := i+1
  }
  return 0
}

def prepareSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (h : ℕ) (l : ℕ), ⌜args = [m,a,h,l]⌝ *
    Assn.list a (column src) * Assn.free h n * Assn.free l m
  post _ args z := ⨆ (a : ℕ) (h : ℕ) (l : ℕ), ⌜args = [m,a,h,l] ∧ z = 0⌝ *
    Assn.list a (column src) * Assn.list h (heads (build src m).adj) *
    Assn.list l (List.ofFn (build src m).links)

theorem prepare_meets {p : Program} (hp : p.procs[f]? = some prepare)
    (hw : 1 < 2^w) :
    Meets w p f ((prepareSpec src).withCost fun _ _ => 50*m+20) := by
  have hlen := column_length src
  sep_enter ghost
  have a₀ : Assn.free h n = Assn.list h (heads (build src 0).adj) :=
    congrArg (Assn.list h) clear
  have b₀ : Assn.free l m = Assn.list l (List.ofFn (build src 0).links) :=
    congrArg (Assn.list l) clear
  sep_apply a₀
  sep_apply b₀
  sep_for (fun i (x : ℕ) => ⟨[m,a,h,l,i,x],i ≤ m,32*(m-i)+6,
    [Assn.list a (column src),Assn.list h (heads (build src i).adj),
      Assn.list l (List.ofFn (build src i).links)]⟩) with x₀
  · let e : Fin m := ⟨i,hhi⟩
    have hx : (column src)[i]'(by omega) = (src e).val := column_get src e
    have hl : (heads (build src i).adj).length = n := List.length_ofFn
    have hm : (List.ofFn (build src i).links).length = m := List.length_ofFn
    have he : (heads (build src i).adj)[(src e).val]'(by omega) =
        ptr ((build src i).adj (src e)) := by simp [heads]
    have hp' : build src (i+1) = push src (build src i) e := build_step src e
    sep_step
    subst x
    sep_run
    all_goals simp only [hx,he,hp',push]
    · exact heads_set (build src i).adj (src e) (e :: _)
    · exact write (build src i).links e _
  · sep_run

end GraphicMI.Ram.Flood
