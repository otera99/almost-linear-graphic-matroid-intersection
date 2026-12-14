module

public import GraphicMI.Ram.PeelState
public import GraphicMI.Ram.IndexedNames
import Mathlib.Tactic.Linarith

/-! Two writes suffice for each insertion and each removal. The unit
interval at an address may be left untouched if its key is absent. -/

@[expose] public section
namespace GraphicMI.Ram.Peel

variable {n m k i x : ℕ} (G : LGraph ℕ (Fin m)) (S : Finset (Fin m))

def Fits (n : ℕ) := ∀ e, G.src e < n ∧ G.dst e < n

def counters (n : ℕ) := List.ofFn fun v : Fin n => mass G S v.val

@[simp] theorem load_length (n : ℕ) : (counters G S n).length = n := List.length_ofFn

@[simp] theorem read {v : ℕ} (h : v < (counters G S n).length) :
    (counters G S n)[v] = mass G S v := by simp [counters]

theorem load_empty : counters G ∅ n = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [mass,edges]

def before (m i : ℕ) := Finset.univ.filter fun e : Fin m => e.val < i

@[simp] theorem before_zero : before m 0 = ∅ := by simp [before]

@[simp] theorem before_all : before m m = Finset.univ := by
  ext i
  simp [before]

theorem before_succ (e : Fin m) : before m (e.val+1) = insert e (before m e.val) := by
  ext i
  simp only [before,Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,Fin.ext_iff]
  omega

theorem load_insert (hg : G.Loopless) (e : Fin m) (n : ℕ) :
    ((counters G (before m e.val) n).set (G.src e)
      (mass G (before m e.val) (G.src e)+value e)).set (G.dst e)
      (mass G (before m e.val) (G.dst e)+value e) =
      counters G (before m (e.val+1)) n := by
  have hne : e ∉ before m e.val := by simp [before]
  rw [before_succ]
  refine List.ext_getElem (by simp) fun v hv _ => ?_
  simp only [List.getElem_set,read,insert_mass G hne]
  by_cases hs : G.src e = v
  · subst v
    simp [(hg e).symm]
  by_cases ht : G.dst e = v
  · subst v
    simp
  simp [hs,ht]

theorem load_erase (hg : G.Loopless) (h : leaf G S x) (n : ℕ) :
    ((counters G S n).set x 0).set (other G h)
      (mass G S (other G h)-mass G S x) = counters G (S.erase (edge G h)) n := by
  refine List.ext_getElem (by simp) fun v hv _ => ?_
  simp only [List.getElem_set,read]
  by_cases hx : v = x
  · subst v
    simp [other_ne G hg h,erase_zero G h]
  by_cases hy : v = other G h
  · subst v
    simp [erase_other G h]
  simp [Ne.symm hx,Ne.symm hy,erase_remote G h hx hy]

theorem bounded (h : Fits G n) {j : ℕ} (hj : j < (ends G).length) :
    (ends G).getD j 0 < n := by
  have hu := List.getElem_mem hj
  simp only [ends,List.mem_append,List.mem_ofFn] at hu
  rw [List.getD_eq_getElem _ _ hj]
  rcases hu with ⟨e,hv⟩ | ⟨e,hv⟩
  · exact hv ▸ (h e).1
  · exact hv ▸ (h e).2

theorem near (hg : Fits G n) {S : Finset (Fin m)} (h : leaf G S x) : other G h < n := by
  have := pair G h
  have := hg (edge G h)
  omega

theorem cursor (hg : Fits G n) (hn : 0 < n) (i : ℕ) : (run G i).x < n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [run_succ,step]
    split
    · exact near G hg ‹_›
    unfold advance
    split
    next hj => exact bounded G hg (by rw [ends_length]; exact hj)
    · exact ih

variable {G}

def indexed (H : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k) : LGraph ℕ (Fin m) :=
  ⟨fun e => Indexed.code (c e,H.src e),fun e => Indexed.code (c e,H.dst e)⟩

theorem indexed_fits (H : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k) :
    Fits (indexed H c) (k*n+1) := by
  intro e
  have h := Nat.mul_le_mul_right n (c e).isLt
  rw [Nat.succ_mul] at h
  simp only [indexed,Indexed.code]
  omega

theorem indexed_loopless (H : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)
    (hg : H.Loopless) : (indexed H c).Loopless := by
  intro e he
  exact hg e (congrArg Prod.snd (Indexed.code_injective he))

theorem indexed_forest (H : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k) :
    (indexed H c).Forest Finset.univ ↔ ∀ j, H.Forest (Finset.univ.filter fun e => c e = j) := by
  rw [← Indexed.forest_iff]
  constructor
  · intro hf e he
    obtain ⟨f,hf,hu⟩ := hf e he
    exact ⟨f ∘ Indexed.code,hf,hu⟩
  intro hf e he
  obtain ⟨f,hf,hu⟩ := hf e he
  let g := Function.extend Indexed.code f (fun _ => false)
  have heq (a : Fin k × Fin n) : g (Indexed.code a) = f a :=
    Function.Injective.extend_apply Indexed.code_injective _ _ _
  refine ⟨g,?_,?_⟩
  · simpa only [LGraph.Cross,indexed,heq,Indexed.graph] using hf
  · intro i hi hne
    simpa only [LGraph.Cross,indexed,heq,Indexed.graph] using hu i hi hne

end GraphicMI.Ram.Peel
