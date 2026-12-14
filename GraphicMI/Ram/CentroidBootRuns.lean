module

public import GraphicMI.Ram.CentroidBoot
public import GraphicMI.Ram.CentroidTrajectory
public import GraphicMI.RoundSolver
import Mathlib.Tactic.Ring

/-!
# End-to-end source construction on a single word RAM

The compact graph, forest, component table and execution time are
independent of all future random tapes. The size parameter for label
magnitudes can be global, even when the current request is tiny.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Boot

open WordRAM WordRAM.Sep WordRAM.Std

variable {n m N d : ℕ} (key : Fin (m+m) → ℕ) (K : LGraph (Fin n) (Fin m))

def bound (m : ℕ) :=
  Compact.bound m + 90*m * Nat.log 2 (2*m) + 376*m + 250

theorem cost_le (hn : n ≤ 2*m) : cost n m + 2 ≤ bound m := by
  have hs := CentroidRoots.cost_le hn
  have he : Compact.cost (m+m) + 2 = Compact.bound m := by
    unfold Compact.cost Compact.bound msortCost
    ring
  unfold bound cost
  omega

theorem runs {w : ℕ} (hs : (Compact.input key).length + scratch m < 2^w)
    (hw : 7 < 2^w) (hx : ∀ x ∈ Compact.input key, x < 2^w)
    (hn : (Compact.names key).card = n)
    (he : Compact.compacted key = srcCells K ++ dstCells K) :
    ∃ S t, Valid K S ∧ t ≤ bound m ∧
      ∀ ω, RunsTo w prog (Compact.input key) ω (output K ++ column n S) t := by
  let input := Compact.input key
  let T := cost n m
  have hp := main_meets key K hs hw hn he
  have hm : ∀ a, initMem input a < 2 ^ w := by
    intro a
    by_cases ha : a < input.length
    · simpa [initMem,List.getElem?_eq_getElem ha] using hx _ (List.getElem_mem ha)
    · rw [zeroFrom_initMem input a (by omega)]
      exact Nat.two_pow_pos _
  have hh : ListAt (initMem input) 0 (input ++ List.replicate (scratch m) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  have hlt : input.length + scratch m < 2^w := hs
  obtain ⟨heap,hlist,hin,hok⟩ := Assn.exists_list_of_listAt (w := w) hh (by simp; omega)
  have pre : (spec key K).pre () [input.length] heap T :=
    Assn.pure_credits_apply.mpr ⟨rfl,by rw [sub_self];exact hlist⟩
  have hdebt : Assn.NoDebt (emitted K) :=
    Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)
  have contract := hp.meetsContract
    (fun _ _ _ => (Assn.noDebt_pure _).mul hdebt) () heap T
  obtain ⟨body,hbody,o,st,time,hrun,⟨⟨_,_,post,hst⟩,_⟩,hcost⟩ :=
    contract [input.length] (initMem input) 0 (fun _ => false) (by simp; omega) ⟨pre,hin,hok,hm⟩
  obtain ⟨_,_,_,_,hd,rfl,_,hpost,_⟩ := post
  obtain ⟨hv,hemit⟩ := Assn.pure_mul_apply.mp hpost
  obtain ⟨S,hh⟩ := (Assn.iSup_apply _ _ _).mp hemit
  obtain ⟨hS,hout⟩ := Assn.pure_mul_apply.mp hh
  have hc : ListAt st.mem 0 (output K ++ column n S) :=
    Assn.listAt_of_list hout ((Heap.in_union hd).mp hst).1
  have hret : o = .returned (output K ++ column n S).length := by
    change o.value = (output K).length + n at hv
    cases o <;> simp [Outcome.value] at hv ⊢ <;> omega
  subst o
  change time ≤ (T : ℤ).toNat at hcost
  have ht : time ≤ T := by omega
  have hle := Compact.card_le key
  exact ⟨S,time+2,hS,(Nat.add_le_add_right ht 2).trans (cost_le (by omega)),
    runsTo_of_deterministic deterministic (runsTo_of_entry hbody (by omega) hrun rfl hc)⟩

theorem fits :
    let w := wordSize 2 (Compact.input key)
    (Compact.input key).length + scratch m < 2^w ∧ 7 < 2^w := by
  have hlen := Compact.input_length key
  have he := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) (Compact.input key)
  have hsq := (Nat.pow_le_pow_left (show 2 + (m+m) + 2 ≤
      (Compact.input key).length + (Compact.input key).foldr max 0 + 2 by omega) 2).trans_lt he
  unfold scratch
  exact ⟨lt_of_le_of_lt (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]) hsq, lt_of_le_of_lt (by nlinarith) hsq⟩

theorem bits_le (hm : m ≤ N) (hkey : ∀ i, key i ≤ (N+2)^d) :
    wordSize 2 (Compact.input key) ≤ 2 * ((d+3) * (Nat.log 2 (N+2) + 1) + 1) := by
  have hmax : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ N + (N+2)^d) → xs.foldr max 0 ≤ N + (N+2)^d := by
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))
  have he := hmax (Compact.input key) (by
    intro x hx
    simp [Compact.input] at hx
    rcases hx with rfl | rfl | ⟨i,rfl⟩
    · omega
    · omega
    · exact (hkey i).trans (Nat.le_add_left _ _))
  have hs : (Compact.input key).length + (Compact.input key).foldr max 0 + 2 ≤ (N+2)^(d+3) := by
    have hd : 1 ≤ (N+2)^d := Nat.one_le_pow d _ (by omega)
    have h₃ : 4 + 3*N + 1 ≤ (N+2)^3 := by nlinarith [Nat.zero_le (N^3)]
    rw [Compact.input_length,pow_add]
    nlinarith
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+2)
  have hp : (N+2)^(d+3) ≤ 2^((d+3) * (Nat.log 2 (N+2) + 1)) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left h.le _
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hs.trans hp)).trans_eq
    (Nat.log_pow (by decide) _)) 1

theorem source {V E : Type*} (G : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ)
    (h : Compact.Faithful G f name) (hl : ∀ i, G.src (f i) ≠ G.dst (f i))
    (hm : m ≤ N) (hkey : ∀ i, Compact.values G f name i ≤ (N+2)^d) :
    let xs := Compact.input (Compact.values G f name)
    wordSize 2 xs ≤ 2 * ((d+3) * (Nat.log 2 (N+2) + 1) + 1) ∧
    ∃ n ≤ 2*m, ∃ (K : LGraph (Fin n) (Fin m)) (v : Fin n ↪ V) (D : Source K N) (t : ℕ),
      Presents G K v f ∧ Tight K ∧ t ≤ bound m ∧
      ∀ ω, RunsTo (wordSize 2 xs) prog xs ω
        ([(selected K m).card,m] ++ srcCells K ++ dstCells K ++
          (D.stage (selected_spanning K)).flags.toList ++ (table n D.roots).toList) t := by
  let K := Compact.graph G f name
  let key := Compact.values G f name
  obtain ⟨v,hv⟩ := Compact.presents G f name h
  obtain ⟨hs,hw⟩ := fits key
  obtain ⟨S,t,hS,ht,hr⟩ := runs key K hs hw
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) rfl (Compact.compacted_graph G f name)
  have hn := (Compact.card_le key).trans_eq (two_mul m).symm
  have hk : K.Loopless := fun e he =>
    hl e ((hv.src e).symm.trans ((congrArg v he).trans (hv.dst e)))
  simp only [output_tables] at hr
  exact ⟨bits_le key hm hkey,_,hn,K,v,⟨S,hS,hk,hn,by simpa using hm⟩,t,
    hv,tight G f name,ht,hr⟩

end GraphicMI.Ram.CentroidRoots.Boot
