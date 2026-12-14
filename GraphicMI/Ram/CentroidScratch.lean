module

public import GraphicMI.Ram.CentroidOneProgram

/-! A contiguous scratch block for one layer. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Median Dfs WordRAM WordRAM.Sep WordRAM.Std

def packet (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : List ℕ) :=
  x₀ ++ x₁ ++ x₂ ++ x₃ ++ x₄ ++ x₅ ++ x₆ ++ x₇ ++ x₈ ++ x₉ ++ x₁₀

def window (n a : ℕ) (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : List ℕ) :=
  Assn.list a x₀ * Assn.list (a+n) x₁ * Assn.list (a+n+n) x₂ * Assn.list (a+n+n+n) x₃ *
  Assn.list (a+n+n+n+n) x₄ * Assn.list (a+n+n+n+n+n) x₅ * Assn.list (a+n+n+n+n+n+n) x₆ *
  Assn.list (a+n+n+n+n+n+n+n) x₇ * Assn.list (a+n+n+n+n+n+n+n+n) x₈ *
  Assn.list (a+n+n+n+n+n+n+n+n+n) x₉ * Assn.list (a+n+n+n+n+n+n+n+n+n+n) x₁₀

theorem split_packet (n a : ℕ) (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : List ℕ)
    (h₀ : x₀.length = n) (h₁ : x₁.length = n) (h₂ : x₂.length = n) (h₃ : x₃.length = n)
    (h₄ : x₄.length = n) (h₅ : x₅.length = n) (h₆ : x₆.length = n) (h₇ : x₇.length = n)
    (h₈ : x₈.length = n) (h₉ : x₉.length = n) :
    Assn.list a (packet x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀) =
      window n a x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ := by
  simp only [packet,window,Assn.list_append,List.length_append,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
    Nat.add_assoc]

theorem zero_packet (n a : ℕ) :
    let v := List.replicate n 0
    Assn.list a (List.replicate (11*n) 0) = window n a v v v v v v v v v v v := by
  have hv : (List.replicate n 0).length = n := List.length_replicate
  dsimp only
  rw [← split_packet _ _ _ _ _ _ _ _ _ _ _ _ _ hv hv hv hv hv hv hv hv hv hv]
  simp only [packet,← List.replicate_add]
  congr 2
  omega

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (part : Fin n → Finset (Fin n))

def scratch :=
  let b := after D K key inc part n
  packet (List.ofFn (Schedule.size key n)) (List.ofFn (Schedule.volume key K.adj n))
    (List.ofFn (Schedule.start key n)) (List.ofFn b.v) (List.ofFn b.u) (List.ofFn b.a)
    b.xs b.ys b.zs (List.ofFn b.s) (List.ofFn b.z)

theorem scratch_len (h : Good key n (after D K key inc part n)) :
    (scratch D K key inc part).length = 11*n := by
  simp only [scratch,packet,List.length_append,List.length_ofFn,h.xs,h.ys,h.zs]
  omega

theorem split_scratch (h : Good key n (after D K key inc part n)) (a : ℕ) :
    let b := after D K key inc part n
    Assn.list a (scratch D K key inc part) =
      window n a (List.ofFn (Schedule.size key n)) (List.ofFn (Schedule.volume key K.adj n))
        (List.ofFn (Schedule.start key n)) (List.ofFn b.v) (List.ofFn b.u) (List.ofFn b.a)
        b.xs b.ys b.zs (List.ofFn b.s) (List.ofFn b.z) :=
  split_packet _ _ _ _ _ _ _ _ _ _ _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn
    List.length_ofFn List.length_ofFn List.length_ofFn h.xs h.ys h.zs List.length_ofFn

end GraphicMI.Ram.CentroidRoots.Sweep
