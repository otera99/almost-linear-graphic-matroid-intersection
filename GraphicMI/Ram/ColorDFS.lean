module

public import GraphicMI.Ram.ColorAdj

/-!
# Directed depth first search in at most n + m elementary iterations

Each iteration pops an edge or finishes a vertex. The stack links of
finished vertices need never be cleared. The iteration number supplies
a strictly increasing discovery timestamp.
-/

@[expose] public section
namespace GraphicMI.Ram.Flood
variable {n m : ℕ} (src dst : Fin m → Fin n) (r : Fin n)

structure Config (n m : ℕ) where
  todo : Rows n m
  stack : List (Fin n)
  prev : Fin n → ℕ
  time : Fin n → ℕ

def start : Config n m :=
  ⟨(build src m).adj,[r],fun _ => 0,Function.update (fun _ => 0) r 1⟩

def consume (s : Config n m) (x : Fin n) (es : List (Fin m)) : Config n m :=
  {s with todo := Function.update s.todo x es}

def openAt (s : Config n m) (y : Fin n) (i : ℕ) : Config n m :=
  {s with stack := y :: s.stack,prev := Function.update s.prev y (ptr s.stack),
          time := Function.update s.time y (i+2)}

def step (i : ℕ) (s : Config n m) : Config n m :=
  match s.stack with
  | [] => s
  | x :: xs =>
    match s.todo x with
    | [] => {s with stack := xs}
    | e :: es =>
      let u := consume s x es
      if s.time (dst e) = 0 then openAt u (dst e) i else u

def walk : ℕ → Config n m
  | 0 => start src r
  | i+1 => step dst i (walk i)

def pending (s : Config n m) := Finset.univ.filter fun x => s.time x = 0

def remaining (s : Config n m) := total s.todo + s.stack.length + (pending s).card

structure Valid (i : ℕ) (s : Config n m) : Prop where
  edges : ∀ x, Chain (build src m).links (s.todo x)
  stack : Chain s.prev s.stack
  live : ∀ x ∈ s.stack, 0 < s.time x
  origin : ∀ x e, e ∈ s.todo x → src e = x
  root : 0 < s.time r
  early : ∀ z, s.time z ≤ i+1
  history : ∀ z, 0 < s.time z → z ≠ r →
    ∃ e, dst e = z ∧ 0 < s.time (src e) ∧ s.time (src e) < s.time z
  active : ∀ e, s.time (dst e) = 0 → e ∈ s.todo (src e) ∧
    (0 < s.time (src e) → src e ∈ s.stack)
  progress : s.stack ≠ [] → remaining s + i ≤ n+m

theorem first : Valid src dst r 0 (start src r) := by
  have h := ready src m le_rfl
  constructor
  · exact h.linked
  · exact ⟨rfl,trivial⟩
  · simp [start]
  · exact fun x e he => ((h.mem x e).mp he).2
  · simp [start]
  · intro z
    by_cases hz : z = r <;> simp [start,hz]
  · intro z hz hn
    simp [start,hn] at hz
  · intro e _
    exact ⟨(h.mem _ _).mpr ⟨e.isLt,rfl⟩,by
      by_cases hz : src e = r <;> simp [start,hz]⟩
  · intro _
    have hp : pending (start src r) = Finset.univ.erase r := by
      ext z
      simp only [pending,Finset.mem_filter,Finset.mem_erase]
      by_cases hz : z = r <;> simp [start,hz]
    have hn := r.isLt
    rw [remaining,hp,Finset.card_erase_of_mem (Finset.mem_univ r)]
    simp [start,h.count]
    omega

variable {src dst r} {i : ℕ} {s : Config n m} {x : Fin n} {xs : List (Fin n)}
    {e : Fin m} {es : List (Fin m)}

theorem Valid.finish (h : Valid src dst r i s) (hx : s.stack = x :: xs) (ht : s.todo x = []) :
    Valid src dst r (i+1) {s with stack := xs} := by
  have hs := h.stack
  rw [hx] at hs
  refine ⟨h.edges,hs.2,fun y hy => h.live y (hx ▸ List.mem_cons_of_mem _ hy),
    h.origin,h.root,fun z => (h.early z).trans (Nat.le_succ _),h.history,?_,?_⟩
  · intro e he
    obtain ⟨hmem,hact⟩ := h.active e he
    refine ⟨hmem,fun hv => ?_⟩
    have hne : src e ≠ x := by rintro hz; simp [hz,ht] at hmem
    simpa [hx,hne] using hact hv
  · intro _
    have hp := h.progress (by simp [hx])
    simp only [remaining,hx,List.length_cons] at hp ⊢
    change total s.todo + xs.length + (pending s).card + (i+1) ≤ _
    omega

theorem pending_skip (s : Config n m) (x : Fin n) (es : List (Fin m)) :
    pending (consume s x es) = pending s := rfl

theorem remaining_skip (ht : s.todo x = e :: es) :
    remaining (consume s x es) + 1 = remaining s := by
  have hp := total_set s.todo x es
  rw [ht,List.length_cons] at hp
  rw [remaining,remaining,pending_skip]
  simp only [consume]
  omega

theorem remaining_open (s : Config n m) (y : Fin n) (i : ℕ) (hy : s.time y = 0) :
    remaining (openAt s y i) = remaining s := by
  have hp : pending (openAt s y i) = (pending s).erase y := by
    ext z
    simp only [pending,Finset.mem_filter,Finset.mem_erase]
    by_cases hz : z = y <;> simp [hz,openAt]
  have hm : y ∈ pending s := by simp [pending,hy]
  have hl := Finset.card_pos.mpr ⟨y,hm⟩
  rw [remaining,remaining,hp,Finset.card_erase_of_mem hm]
  simp only [openAt,List.length_cons]
  omega

theorem Valid.advance (h : Valid src dst r i s) (hx : s.stack = x :: xs)
    (ht : s.todo x = e :: es) :
    let u := consume s x es
    Valid src dst r (i+1) (if s.time (dst e) = 0 then openAt u (dst e) i else u) := by
  let u := consume s x es
  have hv : 0 < s.time x := h.live _ (by simp [hx])
  have ho := h.origin x e (by simp [ht])
  have hp : remaining u + (i+1) ≤ n+m := by
    have hp := h.progress (by simp [hx])
    have ht : remaining u + 1 = remaining s := remaining_skip ht
    omega
  have hc (z : Fin n) : Chain (build src m).links (u.todo z) := by
    have ha := h.edges z
    by_cases hz : z = x
    · subst z; rw [ht] at ha; simpa [u,consume] using ha.2
    simpa [u,consume,hz] using ha
  have hsub (z : Fin n) (a : Fin m) (ha : a ∈ u.todo z) : src a = z := by
    apply h.origin z a
    by_cases hz : z = x
    · subst z; simp [u,consume] at ha; simp [ht,ha]
    simpa [u,consume,hz] using ha
  have hmem (a : Fin m) (ha : s.time (dst a) = 0) (hn : a ≠ e) :
      a ∈ u.todo (src a) := by
    have hm := (h.active a ha).1
    by_cases hz : src a = x
    · rw [hz,ht] at hm
      simpa [u,consume,hz] using (List.mem_cons.mp hm).resolve_left hn
    simpa [u,consume,hz] using hm
  dsimp only
  split
  next hy =>
    let y := dst e
    change Valid src dst r (i+1) (openAt (consume s x es) y i)
    have hn : y ∉ s.stack := fun hm => (h.live y hm).ne' hy
    have he : y ≠ x := fun hz => hv.ne' (hz ▸ hy)
    have hpos (z : Fin n) (hz : 0 < s.time z) : 0 < (openAt u y i).time z := by
      by_cases hz' : z = y <;> simp [openAt,u,consume,hz',hz]
    refine ⟨hc,⟨Function.update_self ..,h.stack.push hn _⟩,?_,hsub,hpos _ h.root,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · simp [openAt]
      exact hpos _ (h.live _ hz)
    · intro z
      by_cases hz : z = y
      · subst z; simp [y,openAt]
      simpa only [openAt,Function.update_of_ne hz,u,consume] using
        (h.early z).trans (Nat.le_succ _)
    · intro z hz hr
      by_cases hz' : z = y
      · subst z
        have hu := h.early x
        exact ⟨e,rfl,hpos _ (ho ▸ hv),by
          simp only [openAt,Function.update_self,ho,Function.update_of_ne he.symm,consume]
          omega⟩
      have hz₀ : 0 < s.time z := by simpa only [openAt,Function.update_of_ne hz',consume] using hz
      obtain ⟨a,ha,hpos',hlt⟩ := h.history z hz₀ hr
      have hne : src a ≠ y := fun h' => hpos'.ne' (h' ▸ hy)
      exact ⟨a,ha,hpos _ hpos',by
        simpa only [openAt,Function.update_of_ne hz',Function.update_of_ne hne,consume] using hlt⟩
    · intro a ha
      have hne : dst a ≠ y := by rintro hh; simp [openAt,hh,y] at ha
      have ha₀ : s.time (dst a) = 0 := by
        simpa only [openAt,Function.update_of_ne hne,consume] using ha
      refine ⟨hmem a ha₀ (by rintro rfl; exact hne rfl),fun hz => ?_⟩
      by_cases hs : src a = y
      · exact List.mem_cons.mpr (.inl hs)
      exact List.mem_cons_of_mem _ ((h.active a ha₀).2 (by
        simpa only [openAt,Function.update_of_ne hs,consume] using hz))
    · intro _
      rw [remaining_open (consume s x es) y i hy]
      exact hp
  next hy =>
    refine ⟨hc,h.stack,h.live,hsub,h.root,fun z => (h.early z).trans
      (Nat.le_succ _),h.history,?_,fun _ => hp⟩
    exact fun a ha => ⟨hmem a ha (by rintro rfl; contradiction),(h.active a ha).2⟩

theorem Valid.step (h : Valid src dst r i s) : Valid src dst r (i+1) (Flood.step dst i s) := by
  unfold Flood.step
  cases hx : s.stack with
  | nil =>
    exact ⟨h.edges,h.stack,h.live,h.origin,h.root,fun z => (h.early z).trans
      (Nat.le_succ _),h.history,h.active,fun hn => (hn hx).elim⟩
  | cons x xs =>
    dsimp only
    cases ht : s.todo x with
    | nil => exact h.finish hx ht
    | cons e es => exact h.advance hx ht

variable (src dst r)

theorem valid (i : ℕ) : Valid src dst r i (walk src dst r i) := by
  induction i with
  | zero => exact first src dst r
  | succ i ih => exact ih.step

def height := (walk src dst r (n+m)).time

structure Order (d : Fin n → ℕ) : Prop where
  root : 0 < d r
  forward : ∀ e, 0 < d (src e) → 0 < d (dst e)
  pred : ∀ z, 0 < d z → z ≠ r → ∃ e, dst e = z ∧ 0 < d (src e) ∧ d (src e) < d z

theorem order : Order src dst r (height src dst r) := by
  let u := walk src dst r (n+m)
  have h : Valid src dst r (n+m) u := valid ..
  refine ⟨h.root,?_,h.history⟩
  intro e he
  by_contra! hn
  have hm := (h.active e (Nat.eq_zero_of_le_zero hn)).2 he
  have hp := h.progress (List.ne_nil_of_mem hm)
  have ht := List.length_pos_of_mem hm
  unfold remaining at hp
  omega

theorem Order.least {src dst : Fin m → Fin n} {r : Fin n} {d : Fin n → ℕ}
    (h : Order src dst r d) (P : Fin n → Prop) (hr : P r)
    (hc : ∀ e, P (src e) → P (dst e)) (z : Fin n) (hz : 0 < d z) : P z := by
  induction ha : d z using Nat.strong_induction_on generalizing z with
  | ind a ih =>
    by_cases he : z = r
    · exact he ▸ hr
    obtain ⟨e,rfl,hpos,hlt⟩ := h.pred z hz he
    exact hc e (ih _ (hlt.trans_eq ha) _ hpos rfl)

end GraphicMI.Ram.Flood
