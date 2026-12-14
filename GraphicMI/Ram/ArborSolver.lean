module

public import GraphicMI.Ram.ArborDecision
public import GraphicMI.Ram.ArborFinish
public import GraphicMI.Ram.ArborLink

/-!
# The adaptive arboricity trial on the RAM

One implementation handles all budgets. The two final packed answers
provide both the partition and an explicit strict density witness.
-/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM Sampling Fresh.Arbor

variable {m n N b w c f R ℓ : ℕ} {δ : ℝ} {p Q : Program}

theorem available (G : LGraph (Fin n) (Fin m)) (hp : p.HasAt f (code Q c f))
    (h : ∀ k, 2 ≤ k → k ≤ m →
      PackTrial.Available G (fun _ => 1) p (f+43) w N (b+1) 1 R k ℓ δ)
    (hR : 8 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ w)
    (hm : 2*m ≤ N) (hN : 8 ≤ N) (hb : 0 < b) (hg : G.Loopless) :
    Available G p f w N b R ℓ δ := by
  obtain ⟨hmain,hsearch,hscan,hinit,hemit,hquery,_⟩ := links hp
  obtain ⟨P,bill,T,Z,hz,ht,he,ht',h₀,h₁⟩ := aggregate G h (by omega : 2 ≤ N)
  have hq := query_meets G hquery ht' h₀ h₁ hR hw hm hN
  have hterm : Terminal G p (f+37) (f+17) w N (b+2) R P bill T := by
    intro l r j q x σ a Y ha hj hx hr hY h
    exact end_body P bill hq hemit ha hj hx hr hY h
  have hloop : Loop G p (f+1) w N (b+2) R P bill T :=
    loop_meets P bill hsearch hscan hq (good P bill he) hterm hg
  have hd : Nat.clog 2 m+2 ≤ N := by
    have : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    omega
  refine ⟨go P (Nat.clog 2 m) 0 m, fare P bill (Nat.clog 2 m) 0 m,
    initTime m + duration m T (Nat.clog 2 m) + 1000,(Nat.clog 2 m+2)*Z,T,Z,
    hz,ht,le_rfl,?_,estimate_go P bill hg he hb (by omega) hd,
    main_meets G hmain hinit hloop hR hw hm hN⟩
  unfold duration allowance
  exact le_trans (by omega) (time_le T hm)

end GraphicMI.Ram.ArborTrial
