module

public import GraphicMI.Ram.CentroidSweepTime

/-! A single Word RAM loop runs the region procedure for every
self-representative, in descending compact vertex order. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Median Dfs EntryScan WordRAM WordRAM.Sep WordRAM.Std

wram_def many (writeP : ℕ)
    (n,d,fst,src,dst,label,nxt,key,sz,vol,seed,seen,seen2,a,ps,cs,ls,s,z,ex,pa,br) {
  for i in 0 .. n {
    p := n-1-i
    if mem[key+p] == p {
      len := mem[sz+p]-1
      fuel := mem[vol+p]
      r := mem[seed+p]
      u := writeP(fuel,r,p,len,d,fst,src,dst,label,nxt,key,seen,seen2,a,ps,cs,ls,s,z,ex,pa,br)
      skip
    }
  }
  return 0
}

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (part : Fin n → Finset (Fin n)) (d : ℕ)

def spec : Spec Unit where
  pre _ args :=
    let b := initial n m
    ⨆ (fst : ℕ) (src : ℕ) (dst : ℕ) (label : ℕ) (nxt : ℕ) (g : ℕ) (sz : ℕ) (vol : ℕ)
      (seed : ℕ) (seen : ℕ) (seen2 : ℕ) (a : ℕ) (ps : ℕ) (cs : ℕ) (ls : ℕ)
      (mass : ℕ) (score : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [n,d,fst,src,dst,label,nxt,g,sz,vol,seed,seen,seen2,a,ps,cs,ls,mass,score,ex,pa,br]⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list src (names D.src) * Assn.list dst (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list g (names key) * Assn.list sz (List.ofFn (Schedule.size key n)) *
    Assn.list vol (List.ofFn (Schedule.volume key K.adj n)) *
    Assn.list seed (List.ofFn (Schedule.start key n)) *
    Assn.list seen (List.ofFn b.v) * Assn.list seen2 (List.ofFn b.u) *
    Assn.list a (List.ofFn b.a) * Assn.list ps b.xs * Assn.list cs b.ys * Assn.list ls b.zs *
    Assn.list mass (List.ofFn b.s) * Assn.list score (List.ofFn b.z) *
    Assn.list ex (Columns.exits b.rows) * Assn.list pa (Columns.parents b.rows d) *
    Assn.list br (Columns.branches b.rows)
  post _ args ret :=
    let b := after D K key inc part n
    let t := Indexed.level some K.adj inc (blocks key K.adj)
    ⨆ (fst : ℕ) (src : ℕ) (dst : ℕ) (label : ℕ) (nxt : ℕ) (g : ℕ) (sz : ℕ) (vol : ℕ)
      (seed : ℕ) (seen : ℕ) (seen2 : ℕ) (a : ℕ) (ps : ℕ) (cs : ℕ) (ls : ℕ)
      (mass : ℕ) (score : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [n,d,fst,src,dst,label,nxt,g,sz,vol,seed,seen,seen2,a,ps,cs,ls,mass,score,ex,pa,br] ∧ ret = 0⌝ *
    Assn.list fst (List.ofFn D.first) * Assn.list src (names D.src) * Assn.list dst (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list g (names key) * Assn.list sz (List.ofFn (Schedule.size key n)) *
    Assn.list vol (List.ofFn (Schedule.volume key K.adj n)) *
    Assn.list seed (List.ofFn (Schedule.start key n)) *
    Assn.list seen (List.ofFn b.v) * Assn.list seen2 (List.ofFn b.u) *
    Assn.list a (List.ofFn b.a) * Assn.list ps b.xs * Assn.list cs b.ys * Assn.list ls b.zs *
    Assn.list mass (List.ofFn b.s) * Assn.list score (List.ofFn b.z) *
    Assn.list ex (Columns.exits t) * Assn.list pa (Columns.parents t d) * Assn.list br (Columns.branches t)

@[simp] theorem after_nil : after D K key inc part 0 = initial n m := by simp [after]

def cost := 520*budget K.adj Finset.univ + 736*n + 20

def Writes (M : Program) (w f : ℕ) := ∀ p, key p = p →
  ∀ b : State n m, (∀ x, b.s x ≤ n) →
  (∀ x ∈ part p, b.v x = 0 ∧ b.u x = 0 ∧ b.s x = 1 ∧ b.z x = offset n) →
    Meets w M f ((Region.spec D (part p) (K.seed (part p) p) p key K.adj inc
      b.a b.v b.u b.s b.z b.rows d).withCost fun _ _ => Region.cost (part p) K.adj)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4500 in
theorem many_meets (P : TreeCuts G T) (j : ℕ) (h : Classes ((K.hierarchy P).block j) key)
    (hs : ByHead K) {M : Program} {w f writeP : ℕ}
    (hw : 1 < 2^w) (hp : M.procs[f]? = some (many writeP))
    (hwrites : Writes D K key inc ((K.hierarchy P).block j) d M w writeP) :
    Meets w M f ((spec D K key inc ((K.hierarchy P).block j) d).withCost fun _ _ => cost K) := by
  let part := (K.hierarchy P).block j
  have ht := bill_zero key K.adj part h
  have hk := names_length key
  have hsz : (List.ofFn (Schedule.size key n)).length = n := List.length_ofFn
  have hvol : (List.ofFn (Schedule.volume key K.adj n)).length = n := List.length_ofFn
  have hseed : (List.ofFn (Schedule.start key n)).length = n := List.length_ofFn
  have hcost : cost K = 520*budget K.adj Finset.univ+736*n+20 := rfl
  sep_enter
  sep_for (fun i (q : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let b := after D K key inc part i
    ⟨[n,d,fst,src,dst,label,nxt,g,sz,vol,seed,seen,seen2,a,ps,cs,ls,mass,score,ex,pa,br,
      i,q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2],i ≤ n,
      110*(n-i)+6+bill key K.adj part i,
      [Assn.list fst (List.ofFn D.first),Assn.list src (names D.src),Assn.list dst (names D.dst),
       Assn.list label (List.ofFn D.label),Assn.list nxt (List.ofFn D.next),
       Assn.list g (names key),Assn.list sz (List.ofFn (Schedule.size key n)),
       Assn.list vol (List.ofFn (Schedule.volume key K.adj n)),Assn.list seed (List.ofFn (Schedule.start key n)),
       Assn.list seen (List.ofFn b.v),Assn.list seen2 (List.ofFn b.u),
       Assn.list a (List.ofFn b.a),Assn.list ps b.xs,Assn.list cs b.ys,Assn.list ls b.zs,
       Assn.list mass (List.ofFn b.s),Assn.list score (List.ofFn b.z),
       Assn.list ex (Columns.exits b.rows),Assn.list pa (Columns.parents b.rows d),
       Assn.list br (Columns.branches b.rows)]⟩) with ⟨u₁,u₂,u₃,u₄,u₅⟩
  · let p : Fin n := ⟨n-1-i,by omega⟩
    let U := part p
    let b := after D K key inc part i
    have hg : Good key i b := good D K key inc P j h hhi.le
    have hh : (names key)[n-1-i] = (key p).val := by simp [names,p]
    have hb := bill_step key K.adj part hhi
    have hstep := after_step D K key inc part hhi
    dsimp only at hb hstep
    sep_step
    subst p_1
    sep_step
    · have he : key p = p := Fin.ext (hh.symm.trans hcond)
      have hx (x) (hx : x ∈ U) := hg.clear x (by
        rw [(h.mem p x).mpr hx,he]
        change n-1-i < n-i
        omega)
      have hwri := hwrites p he b hg.sizes hx
      obtain ⟨h₁,h₂,h₃⟩ := Schedule.facts key K.adj h p he
      have hr : (List.ofFn (Schedule.start key n))[n-1-i] = (K.seed U p).val := by
        rw [List.getElem_ofFn,hs]
        exact h₃
      have hl : (List.ofFn (Schedule.size key n))[n-1-i] = U.card := by
        rw [List.getElem_ofFn]
        exact h₁
      have hf : (List.ofFn (Schedule.volume key K.adj n))[n-1-i] = budget K.adj U := by
        rw [List.getElem_ofFn]
        exact h₂
      have hn : U.card ≤ n := U.card_le_univ.trans_eq (by simp)
      have hlen : U.card-1 ≤ n := by omega
      have hx' : (b.xs.take (U.card-1)).length = U.card-1 :=
        List.length_take_of_le (hlen.trans_eq hg.xs.symm)
      have hy' : (b.ys.take (U.card-1)).length = U.card-1 :=
        List.length_take_of_le (hlen.trans_eq hg.ys.symm)
      have hz' : (b.zs.take (U.card-1)).length = U.card-1 :=
        List.length_take_of_le (hlen.trans_eq hg.zs.symm)
      rw [ite_eq_left he] at hb hstep
      rw [hstep]
      iterate 3 sep_step
      rw [hl] at hlen_1
      rw [hr] at hr_1
      rw [hf] at hfuel
      subst len r fuel
      sep_apply list_split ps (xs := b.xs) (h := U.card-1) (hlen.trans_eq hg.xs.symm)
      sep_apply list_split cs (xs := b.ys) (h := U.card-1) (hlen.trans_eq hg.ys.symm)
      sep_apply list_split ls (xs := b.zs) (h := U.card-1) (hlen.trans_eq hg.zs.symm)
      sep_step from (b.xs.take (U.card-1),b.ys.take (U.card-1),b.zs.take (U.card-1))
      let l := Region.second D U (K.seed U p) p key K.adj b.a
      have ho := Region.order D U p key b.a P K ((K.hierarchy P).block_nonempty j p)
        ((K.hierarchy P).block_good j p) (fun x => by simpa only [he] using h.mem p x)
      have ho' : l.state.pairs.length = U.card-1 := by rw [← ho.length,Nat.add_sub_cancel]
      sep_apply list_join ps (xs := parent l.state.pairs) (ys := b.xs.drop (U.card-1))
        (h := U.card-1) ((parent_length _).trans ho')
      sep_apply list_join cs (xs := child l.state.pairs) (ys := b.ys.drop (U.card-1))
        (h := U.card-1) ((child_length _).trans ho')
      sep_apply list_join ls (xs := Columns.labels inc l.state.pairs) (ys := b.zs.drop (U.card-1))
        (h := U.card-1) ((Columns.labels_len _ _).trans ho')
      sep_run
      rw [hb]
      dsimp only [part,p]
      omega
    · have he : key p ≠ p := fun he => hcond (hh.trans (congrArg Fin.val he))
      rw [ite_eq_right he] at hb hstep
      rw [hstep]
      sep_run
  · have hr := rows_eq D K key inc P j h hs
    sep_run <;> rw [hr]

end GraphicMI.Ram.CentroidRoots.Sweep
