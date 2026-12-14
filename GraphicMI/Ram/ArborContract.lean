module

public import GraphicMI.Ram.ColorEmit
public import GraphicMI.Ram.ColorScan
public import GraphicMI.Ram.PackContract
public import GraphicMI.Ram.FreshBoundary

/-! Input and output of one adaptive arboricity search attempt. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling LGraph Fresh.Arbor PackTrial
open scoped ENNReal

variable {m n k : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}

def key (G : LGraph (Fin n) (Fin m)) := Compact.values G (.refl _) Fin.val
def vertices (G : LGraph (Fin n) (Fin m)) := (Compact.names (key G)).card
noncomputable def graph (G : LGraph (Fin n) (Fin m)) :
    LGraph (Fin (vertices G)) (Fin m) := Compact.graph G (.refl _) Fin.val

theorem presents (G : LGraph (Fin n) (Fin m)) : ∃ v, Presents G (graph G) v (.refl _) :=
  Compact.presents G (.refl _) Fin.val (fun _ _ h => Fin.ext h)

theorem forest (S : Finset (Fin m)) : (graph G).Forest S ↔ G.Forest S := by
  obtain ⟨_,hv⟩ := presents G
  simpa using hv.forest_iff S

noncomputable def compressed (B : G.Blocks k S) : (graph G).Blocks k S :=
  ⟨B.assign,fun i => (forest _).mpr (B.independent i),B.separate,B.covers⟩

noncomputable def mask (B : G.Blocks k S) : List ℕ :=
  if h : S.card < m then
    ColorPath.bitmap (graph G) (ColorPath.witness (compressed B) (ColorPath.finds (compressed B) h).choose)
  else List.replicate (m+m) 0

@[simp] theorem mask_length (B : G.Blocks k S) : (mask B).length = m+m := by
  unfold mask
  split <;> simp

noncomputable def output (B : Boundary G) : List ℕ :=
  B.hi :: (ColorPublisher.colors B.high.blocks ++ mask B.low.blocks)

noncomputable def data : Option (Boundary G) → List ℕ
  | none => List.replicate (m+m+m+1) 0
  | some B => output B

@[simp] theorem output_length (B : Boundary G) : (output B).length = m+m+m+1 := by
  simp [output]; omega

@[simp] theorem data_length (Z : Option (Boundary G)) : (data Z).length = m+m+m+1 := by
  cases Z <;> simp [data]

def args (x : PackTrial.Addr) (m N b : ℕ) := [m,x.s,x.t,x.sg,x.sz,x.base,N,b,1]

noncomputable def after (G : LGraph (Fin n) (Fin m)) (x : PackTrial.Addr)
    (w : ℕ) (Z : Option (Boundary G)) (last : ℕ) :=
  PackTrial.input G (fun _ => 1) x * (x.base ↦ Child.status Z) *
    Assn.list (x.base+1) (data Z) * Fresh.Driver.tail w last

variable (G : LGraph (Fin n) (Fin m)) (p : Program) (f w N b R : ℕ)

def stride (m : ℕ) := 2*(Nat.clog 2 m+2)+2

def Trial (Rnd : Attempt (Boundary G)) (bill : Sampling.Cost) (t : ℕ) :=
  ∀ {j : ℕ} {x : PackTrial.Addr} {st : State} {hf : Heap} {as' : List Expr} {q : ℕ}
      {ω : Bits} {result : Option (Boundary G)} (reg : ℕ),
    j+stride m ≤ (N+2)^1 → x.base ≤ frontier N R j →
    WordsOk w st → evalArgs w st as' = some (args x m N b) →
    Owned w hf (PackTrial.before G (fun _ => 1) x w) st →
    Rnd.read (skipBits st.pos ω) = some (q,result) →
    ∃ z u last, Runs w p ω (.call reg f as') st .normal z u ∧
      (u : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + ((t+argsSize as' : ℕ) : ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs reg last ∧
      x.base < last ∧ last < 2^w ∧ last ≤ frontier N R (j+stride m) ∧
      Owned w hf (after G x w result last) z

def Available (ℓ : ℕ) (δ : ℝ) :=
  ∃ (Rnd : Attempt (Boundary G)) (bill : Sampling.Cost) (t z T Z : ℕ),
    Z ≤ envelope N (scaledRounds N (b+2) 1) ∧
    Real.log ((N : ℝ)+2)^ℓ * ((T+50*Z : ℕ) : ℝ) ≤ 2*(m+1 : ℝ)*((N : ℝ)+2)^δ ∧
    z ≤ (Nat.clog 2 m+2)*Z ∧ t ≤ (Nat.clog 2 m+3)*(T+1000000*(m+1)*Ram.bits N^2) ∧
    Estimate Rnd Boundary.Valid bill z (N^b) ∧
    Trial G p f w N (b+2) R Rnd bill t

end GraphicMI.Ram.ArborTrial
