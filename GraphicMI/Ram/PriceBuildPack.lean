module

public import GraphicMI.Ram.PriceBuildSurface
public import GraphicMI.Ram.PriceBuildLabels

/-! Memory layout for a complete invocation of the price driver. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

variable {m n p : ℕ} (R : Rows p) (x : Fin p → ℕ) (V : Rows (p+p+n))
  (N B : ℕ) (a : Fin m → ℤ) (F : Finset (Fin m))

def scratch (n : ℕ) := n+1+2*(n+1)+(n+1)

def packSize (m n p : ℕ) := 3*m+scratch n+4*(p+p+n)+size n p+9

def packed := List.ofFn (words B a) ++ List.ofFn (location (m := m)) ++ Restrict.bitmap F ++
    List.replicate (scratch n) 0 ++ List.ofFn V.src ++ List.ofFn V.dst ++
    List.ofFn (V.weight (N*B)) ++ List.replicate (p+p+n) 0 ++
    Field.rows (fields (table R x n)) ++
    [N,(fields (table R x n)).length,n,N*B,p+p+n,n+1,0,B,m]

theorem size_table : size n p = (fields (table R x n)).length*3 := by
  rw [size,rowSpace,table_length]
  omega

@[simp] theorem packed_length :
    (packed R x V N B a F).length = packSize m n p := by
  simp only [packed,List.length_append,List.length_ofFn,Restrict.bitmap_length,
    List.length_replicate,Field.rows_length,List.length_cons,List.length_nil,packSize]
  rw [size_table R x]
  omega

theorem open_packed (buf : ℕ) :
    let q := p+p+n
    let s := buf+m+m+m
    let u := s+scratch n
    let dst := u+q+q+q+q
    Assn.free buf (packSize m n p) =
    Assn.free buf m * Assn.free (buf+m) m * Assn.free (buf+m+m) m *
    Assn.free s (scratch n) *
    Assn.free u q * Assn.free (u+q) q * Assn.free (u+q+q) q * Assn.free (u+q+q+q) q *
    Assn.free dst (size n p) * Assn.list (dst+size n p) [0,0,0,0,0,0,0,0,0] := by
  intro q s u dst
  change Assn.free buf (3*m+scratch n+4*q+size n p+9) = _
  rw [show 3*m+scratch n+4*q+size n p+9 =
    m+m+m+scratch n+q+q+q+q+size n p+9 by omega]
  simp only [Assn.free_add',← Nat.add_assoc]
  rfl

theorem close_packed (buf : ℕ) :
    let q := p+p+n
    let s := buf+m+m+m
    let u := s+scratch n
    let dst := u+q+q+q+q
    Assn.list buf (List.ofFn (words B a)) *
    Assn.list (buf+m) (List.ofFn (location (m := m))) * Assn.list (buf+m+m) (Restrict.bitmap F) *
    Assn.free s (scratch n) *
    Assn.list u (List.ofFn V.src) * Assn.list (u+q) (List.ofFn V.dst) *
    Assn.list (u+q+q) (List.ofFn (V.weight (N*B))) * Assn.free (u+q+q+q) q *
    Assn.list dst (Field.rows (fields (table R x n))) *
    Assn.list (dst+(fields (table R x n)).length*3)
      [N,(fields (table R x n)).length,n,N*B,q,n+1,0,B,m] =
    Assn.list buf (packed R x V N B a F) := by
  dsimp only
  simp only [packed,Assn.list_append,List.length_append,List.length_ofFn,
    Restrict.bitmap_length,List.length_replicate,Field.rows_length,← Nat.add_assoc]
  rfl

end GraphicMI.Ram.PriceBuild
