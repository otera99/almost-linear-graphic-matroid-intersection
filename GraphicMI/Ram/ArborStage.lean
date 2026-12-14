module

public import GraphicMI.Ram.ArborBody

/-! Reading and checking a status while preserving the unconsumed suffix. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

variable {m n k N b w f T R j J u q l r : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    {a : Slots} {x : PackTrial.Addr} {hf : Heap} {st : State} {ω : Bits}

structure Bounds (m n w : ℕ) (a : Slots) : Prop where
  small : 8 < 2^w
  wide : 2*m*m+2*m+1 < 2^w
  fit : 4*m+2 < 2^w
  flags : a.u m+m < 2^w
  x : a.x+m+m < 2^w
  h : a.h+29*m < 2^w
  d : a.d+(m+m+m+2) < 2^w

def allowance (m T : ℕ) := queryTime m T + 1000*(m+1)
def duration (m T t : ℕ) := (t+2)*allowance m T + emitTime m + 1000

def extra (G : LGraph (Fin n) (Fin m)) (a : Slots) :=
  endpoints G a.x * Assn.free a.h (29*m) * reserved a.d m

noncomputable def startAt (G : LGraph (Fin n) (Fin m)) (x : PackTrial.Addr) (a : Slots) (w : ℕ) :=
  beforeQuery G x (a.u m) w * extra G a

noncomputable def endAt (G : LGraph (Fin n) (Fin m)) (x : PackTrial.Addr) (a : Slots)
    (w : ℕ) (Z : Option (Boundary G)) (y : ℕ) :=
  PackTrial.input G (fun _ => 1) x * answer a.d Z * tail w y

def fits (w N R base J y : ℕ) := base ≤ y ∧ y < 2^w ∧ y ≤ frontier N R J

theorem frontier_le (h : j ≤ J) : frontier N R j ≤ frontier N R J := by
  unfold frontier
  gcongr

theorem before_flat : Flat (beforeQuery G x u w) := by
  unfold beforeQuery PackTrial.before PackTrial.input tail
  repeat' first | apply Flat.free | apply Flat.list | apply Flat.mul

theorem start_flat : Flat (startAt G x a w) := by
  apply Flat.mul before_flat
  unfold extra endpoints reserved
  repeat' first | apply Flat.free | apply Flat.list | apply Flat.mul

theorem query_done {Z : Option (G.Packed k)} {y : ℕ}
    (ho : Owned w hf (afterQuery G x (a.u m) w Z y * extra G a) st) :
    st.mem x.base = Child.status Z ∧
    Owned w hf (startAt G (restart x y) a w *
      Assn.list (x.base+1) (ColorPublisher.field (PackTrial.assign Z))) st := by
  have he : afterQuery G x (a.u m) w Z y * extra G a =
      (x.base ↦ Child.status Z) * (startAt G (restart x y) a w *
        Assn.list (x.base+1) (ColorPublisher.field (PackTrial.assign Z))) := by
    unfold afterQuery startAt beforeQuery PackTrial.before PackTrial.input restart
    dsimp only
    ac_rfl
  rw [he] at ho
  refine ⟨cell ho,?_⟩
  rw [mul_comm] at ho
  exact drop ho (Flat.cell _ _)

theorem none_done (ho : Owned w hf (startAt G x a w) st) :
    Owned w hf (endAt G x a w none x.base) st := by
  let F := Assn.list (a.u m) (flags (graph G)) * endpoints G a.x * Assn.free a.h (29*m)
  have he : startAt G x a w = endAt G x a w none x.base * F := by
    unfold startAt endAt beforeQuery PackTrial.before extra F
    rw [answer_none]
    ac_rfl
  rw [he] at ho
  refine drop ho ?_
  unfold F endpoints
  repeat' first | apply Flat.free | apply Flat.list | apply Flat.mul

def issue (f reg slot : ℕ) (as' : List Expr) (next : Stmt) :=
  Stmt.seq (.call reg f as') (.cond (.load (.reg slot)) next (.ret (.reg reg)))

theorem issue_runs {reg slot t y : ℕ} {v : State} {as' : List Expr}
    (next : Stmt) (flag : ℕ)
    (hr : Runs w p ω (.call reg f as') st .normal v t)
    (hh : v.mem (v.regs slot) = flag)
    {z : State} {s : ℕ}
    (h : Runs w p ω (if flag = 0 then .ret (.reg reg) else next) v (.returned y) z s) :
    Runs w p ω (issue f reg slot as' next) st (.returned y) z (t+4+s) := by
  have he : (Expr.load (.reg slot)).eval w v = some flag :=
    Expr.eval_load_of_eq (Expr.eval_reg_of_eq rfl) hh
  refine runs_seq_iff.mpr (.inr ⟨_,_,_,hr,runs_cond_iff.mpr ⟨flag,s,he,h,rfl⟩,?_⟩)
  change _ = t+(2+s+1)+1
  omega

theorem stage {reg slot : ℕ} {as' : List Expr} {Q : Attempt (G.Packed k)}
    {bill : Cost} {Z : Option (G.Packed k)} {σ : Bits} {F : Assn}
    (hq : Query G p f w N b R k Q bill T)
    (hj : j+2 ≤ (N+2)^1) (hx : x.base ≤ frontier N R j)
    (hu : a.u m+m < 2^w) (hs : Q.read σ = some (q,Z)) (hσ : skipBits st.pos ω = σ)
    (hword : WordsOk w st) (hv : evalArgs w st as' = some (x.args m N b 1 k ++ [a.u m]))
    (ho : Owned w hf (startAt G x a w * F) st) (ht : st.regs slot = x.base) (hne : slot ≠ reg)
    (next : Stmt) :
    ∃ v, ∃ t y : ℕ, WordsOk w v ∧ v.regs = Function.update st.regs reg y ∧ v.pos = st.pos+q ∧
      (t:ℝ≥0∞) ≤ bill σ + ((queryTime m T+argsSize as'+4:ℕ):ℝ≥0∞) ∧
      (x.base+m+1 ≤ y ∧ y < 2^w ∧ y ≤ frontier N R (j+2)) ∧
      Owned w hf (startAt G (restart x y) a w *
        Assn.list (x.base+1) (ColorPublisher.field (PackTrial.assign Z)) * F) v ∧
      ∀ {z : State} {s out : ℕ},
        Runs w p ω (if Child.status Z = 0 then .ret (.reg reg) else next) v (.returned out) z s →
        Runs w p ω (issue f reg slot as' next) st (.returned out) z (t+s) := by
  obtain ⟨v,t,y,hr,hcost,hpos,hregs,hy,hpost⟩ :=
    (Call.frame (Call.frame (@hq j (a.u m) q x σ Z hj hx hu hs) before_flat (extra G a)) (start_flat (a := a)) F)
      reg hword hv ho hσ
  obtain ⟨_,hpost,hjoin⟩ := hpost.split (by
    unfold afterQuery PackTrial.input extra endpoints reserved tail
    repeat' first | apply Flat.free | apply Flat.list | apply Flat.cell | apply Flat.mul)
  obtain ⟨he,hout⟩ := query_done hpost
  refine ⟨v,t+4,y,(hr.wordsOk hword).1,hregs,hpos,?_,hy,hjoin hout,?_⟩
  · push_cast
    exact (add_le_add_left hcost 4).trans_eq (by ac_rfl)
  · intro z s out hs
    exact issue_runs next _ hr (by rw [hregs,Function.update_of_ne hne,ht]; exact he) hs

theorem ret_last {reg y : ℕ} (h : st.regs reg = y) :
    Runs w p ω (.ret (.reg reg)) st (.returned y) st 2 :=
  runs_ret_iff.mpr ⟨y,Expr.eval_reg_of_eq h,rfl,rfl,rfl⟩

end GraphicMI.Ram.ArborTrial
