module

public import GraphicMI.Ram.WiringExchange

/-! A layout independent of the number of occupied matrix cells.
The next phase may reuse the original mask and both endpoint columns. -/

@[expose] public section
namespace GraphicMI.Ram.CentroidRoots.Wire
open WordRAM WordRAM.Sep Sparse

def space (m c : ℕ) := m+(m+(m+(m+(m+(c+(c+(c+c)))))))

theorem space_eq (m c : ℕ) : space m c = 5*m+4*c := by unfold space; omega

def addr (x m c : ℕ) : SideAddr :=
  ⟨x+m,x+m+m,x+m+m+m+m+m+c,x+m+m+m+m+m+c+c⟩

def ta (x m : ℕ) := x+m+m+m
def tb (x m : ℕ) := x+m+m+m+m
def out (x m c : ℕ) := x+m+m+m+m+m+c+c+c

private theorem leading {g c : ℕ} (x : ℕ) (h : g ≤ c) :
    Assn.free x c = Assn.list x (List.replicate g 0) * Assn.free (x+g) (c-g) := by
  rw [← Assn.free_add,Nat.add_sub_of_le h]

theorem scratch {g c : ℕ} (x m : ℕ) (hg : g ≤ c) :
    let u := x+m+m+m+m+m
    Assn.free x (space m c) =
      Assn.list x (List.replicate m 0) *
      Assn.list (x+m) (List.replicate m 0) *
      Assn.list (x+m+m) (List.replicate m 0) *
      Assn.list (x+m+m+m) (List.replicate m 0) *
      Assn.list (x+m+m+m+m) (List.replicate m 0) *
      Assn.list u (List.replicate c 0) *
      Assn.list (u+c) (List.replicate g 0) * Assn.free (u+c+g) (c-g) *
      Assn.list (u+c+c) (List.replicate g 0) * Assn.free (u+c+c+g) (c-g) *
      Assn.list (u+c+c+c) (List.replicate g 0) * Assn.free (u+c+c+c+g) (c-g) := by
  dsimp only [space]
  iterate 6 rw [Assn.free_add]
  rw [Assn.free_add',Assn.free_add',leading _ hg,leading _ hg,leading _ hg]
  simp only [mul_assoc]

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (L : Side G T N)

def source (src dst flag : ℕ) :=
  Assn.list src (EntryScan.names G.src) * Assn.list dst (EntryScan.names G.dst) *
    Assn.list flag (List.ofFn (maskBit L.flags))

def sparse (e parent br : ℕ) :=
  Assn.list e (List.ofFn (edge L.matrix)) * Assn.list parent (List.ofFn (pa L.matrix)) *
    Assn.list br (List.ofFn (branch L.matrix))

def extra (x : ℕ) :=
  Assn.list (ta x m) (L.tagList false) * Assn.list (tb x m) (L.tagList true) *
    Assn.list (out x m (cells n N))
      (Exchange.labels (Equiv.refl _) L.matchesRows.gates L.shape.realization)

def produced (x : ℕ) := (L.buffer (addr x m (cells n N))).mem * extra L x

theorem gates_le : L.g ≤ cells n N := by
  have h := Prefix.count_le (edge L.matrix) (cells n N)
  rw [occupied] at h
  exact h

end GraphicMI.Ram.CentroidRoots.Wire
