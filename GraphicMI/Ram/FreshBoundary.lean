module

public import GraphicMI.Ram.FreshArbor

/-! # Packing queries at adjacent budgets certify the arboricity -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Arbor
open LGraph Adaptive Driver

structure Boundary {m n : ℕ} (G : LGraph (Fin n) (Fin m)) where
  hi : ℕ
  low : G.Packed (hi-1)
  high : G.Packed hi

variable {m n k l r t N b A : ℕ} {G : LGraph (Fin n) (Fin m)}
    (C : Machine N b A) (X : CentroidRoots.Source G N)
    (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N)

structure Boundary.Valid (B : Boundary G) : Prop where
  bounded : B.hi ≤ m
  maximum : G.MaximumPacking (B.hi-1) B.low.labels
  full : B.high.labels = Finset.univ
  short : 0 < m → B.low.labels.card < m
  least : ∀ j, G.Packing j Finset.univ → B.hi ≤ j

structure Window (G : LGraph (Fin n) (Fin m)) (l r t : ℕ) : Prop where
  bounded : r ≤ m
  gap : r-l ≤ 2^t
  order : 0 < m → l < r
  low : 0 < m → ¬ G.Packing l Finset.univ
  high : G.Packing r Finset.univ

theorem initial_window (hg : G.Loopless) : Window G 0 m (Nat.clog 2 m) := by
  refine ⟨le_rfl,Nat.le_pow_clog (by decide) _,fun h => h,?_,?_⟩
  · intro h hp
    have hh := congrArg Finset.card (packing_zero_iff.mp hp)
    simp at hh
    omega
  · simpa using G.packing_singletons hg

theorem Window.step (W : Window G l r (t+1)) (h : l+1 < r)
    {B : G.Packed ((l+r)/2)} (hB : G.MaximumPacking ((l+r)/2) B.labels) :
    if B.labels.card = m then Window G l ((l+r)/2) t else Window G ((l+r)/2) r t := by
  have hg := W.gap
  have hm := W.bounded
  rw [pow_succ] at hg
  split
  next he =>
    have hb : B.labels = Finset.univ := Finset.eq_univ_of_card _ (by simpa using he)
    exact ⟨by omega,by omega,fun _ => by omega,W.low,by rw [←hb]; exact hB.1⟩
  next he =>
    refine ⟨hm,by omega,fun _ => by omega,?_,W.high⟩
    intro _ hc
    have hle := hB.2 _ hc
    have hle' : B.labels.card ≤ m := B.labels.card_le_univ.trans_eq (by simp)
    simp only [Finset.card_univ,Fintype.card_fin] at hle
    omega

def pairAt (r : ℕ) (L : Option (G.Packed (r-1))) (R : Option (G.Packed r)) :=
  L.bind fun x => R.map fun y => (⟨r,x,y⟩ : Boundary G)

noncomputable def endAt (r : ℕ) : Plan N b A (Boundary G) :=
  fork (query C X hn (r-1)) (query C X hn r) (pairAt r)

noncomputable def search : ℕ → ℕ → ℕ → Plan N b A (Boundary G)
  | 0,_,r => endAt C X hn r
  | t+1,l,r =>
    if l+1 < r then
      (query C X hn ((l+r)/2)).bind fun x =>
        match x with
        | none => .ret none
        | some B =>
          if B.labels.card = m then search t l ((l+r)/2)
          else search t ((l+r)/2) r
    else endAt C X hn r

noncomputable def run := search C X hn (Nat.clog 2 m) 0 m

def Valid (x : Option (Boundary G)) := ∀ B, x = some B → B.Valid

theorem end_all (hw : Window G l r t) (h : r ≤ l+1) : All Valid (endAt C X hn r) := by
  apply (query_all C X hn (r-1)).bind
  intro L hL
  apply (query_all C X hn r).bind
  intro R hR B he
  obtain ⟨a,ha,hmap⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hmap
  have hl := hL a ha
  have hr := hR b hb
  have hu : b.labels = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm b.labels.card_le_univ
      (by simpa only [Finset.card_univ] using hr.2 _ hw.high))
  have hs (hm : 0 < m) : ¬ G.Packing (r-1) Finset.univ := by
    have := hw.order hm
    rw [show r-1=l by omega]
    exact hw.low hm
  refine ⟨hw.bounded,hl,hu,?_,?_⟩
  · intro hm
    have hi : a.labels.card ≤ m := a.labels.card_le_univ.trans_eq (by simp)
    change a.labels.card < m
    by_contra! hge
    have ha' : a.labels = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    apply hs hm
    rw [←ha']
    exact hl.1
  · intro j hj
    change r ≤ j
    have := hw.bounded
    by_contra! hlt
    exact hs (by omega) (hj.mono_budget (by omega))

theorem search_all (hw : Window G l r t) : All Valid (search C X hn t l r) := by
  induction t generalizing l r with
  | zero =>
    have := hw.gap
    rw [pow_zero] at this
    exact end_all C X hn hw (by omega)
  | succ t ih =>
    rw [search]
    split
    next h =>
      apply (query_all C X hn _).bind
      rintro (_|B) hx
      · exact fun _ h => by cases h
      · have hs := hw.step h (B := B) (hx _ rfl)
        dsimp only
        split
        next h => exact ih (by rwa [ite_eq_left h] at hs)
        next h => exact ih (by rwa [ite_eq_right h] at hs)
    next h => exact end_all C X hn hw (by omega)

theorem run_all : All Valid (run C X hn) :=
  search_all _ _ _ (initial_window X.loopless)

end GraphicMI.Ram.Fresh.Arbor
