module

public import GraphicMI.Ram.ExchangePolicy
public import GraphicMI.Ram.AssembleCode

/-! The update consumes the two read-only slices of the solver output.
Temporary endpoint and flow buffers live next to the Euler workspace. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (L : Side G T N)

def space (m o g : ℕ) :=
  let a := sideLen m o g + m
  a*15 + (a + (a + (a + ScaledExchange.space m o g)))

theorem slice (z : ℕ) :
    let a := len L
    let src := z+a*15
    Assn.free z (space m L.o L.g) =
    Assn.free z (a*15) * Assn.free src a * Assn.free (src+a) a * Assn.free (src+a+a) a *
      Assn.free (src+a+a+a) (ScaledExchange.space m L.o L.g) := by
  simp only [space,len,Assn.free_add',mul_assoc]

theorem ready (x : ℕ) :
    let p := Wire.addr x m (cells n N)
    (L.buffer p).mem * Wire.extra L x =
      L.exchangeData (Wire.ta x m) (Wire.tb x m) p.s p.t p.v (Wire.out x m (cells n N)) *
      Assn.list p.u (L.wiring.exits.map optIndex) := by
  dsimp only [SideBuffer.mem,Side.buffer,Side.exchangeData,Wire.extra]
  rw [L.gateLabels]
  ac_rfl

theorem space_bound (m o g : ℕ) :
    space m o g ≤ 70*(m+o+g+1) := by
  dsimp only [space,ScaledExchange.space,ScaledExchange.size,ScaledExchange.count,sideLen]
  omega

end GraphicMI.Ram.Project
