module

public import GraphicMI.Ram.WriteInt

/-! A fixed-width representation of an instance on the host, including
signed costs and demands. Two sequential passes suffice to determine
the limb width and emit the solver representation. -/

@[expose] public section
namespace GraphicMI.Ram
open MinCostFlow

inductive Field
  | raw (x : ℕ)
  | signed (z : ℤ)

namespace Field

def code : Field → ℕ
  | .raw _ => 0
  | .signed _ => 1

def val : Field → ℤ
  | .raw x => x
  | .signed z => z

def record (x : Field) := [x.code,signWord x.val,x.val.natAbs]

def emit (k : ℕ) : Field → List ℕ
  | .raw x => [x]
  | .signed z => encodeInt k z

def width (x : Field) := intBits x.val

def rows (xs : List Field) := xs.flatMap record

def words (k : ℕ) (xs : List Field) := xs.flatMap (emit k)

def total (xs : List Field) := (xs.map width).sum

@[simp] theorem rows_length (xs : List Field) : (rows xs).length = xs.length * 3 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (record x ++ rows xs).length = (xs.length+1)*3
    rw [List.length_append,ih,Nat.succ_mul,Nat.add_comm]
    rfl

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (x : Field) (xs : List Field) :
    total (x :: xs) = x.width + total xs := by simp [total]

theorem total_append (xs ys : List Field) :
    total (xs ++ ys) = total xs + total ys := by simp [total]

theorem total_take_le (xs : List Field) (i : ℕ) : total (xs.take i) ≤ total xs := by
  have h := total_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  omega

theorem total_succ (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    total (xs.take (i+1)) = total (xs.take i) + (Nat.log 2 xs[i].val.natAbs + 2) := by
  rw [List.take_add_one,List.getElem?_eq_getElem hi,Option.toList_some,total_append]
  simp [width,intBits]

theorem row_split (a : ℕ) (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    let p := a + i*3
    WordRAM.Assn.list p (rows (xs.drop i)) =
      WordRAM.Assn.list p xs[i].record *
      WordRAM.Assn.list (a + (i+1)*3) (rows (xs.drop (i+1))) := by
  dsimp only
  rw [List.drop_eq_getElem_cons hi,rows,List.flatMap_cons,WordRAM.Assn.list_append]
  rw [show a + i*3 + xs[i].record.length = a + (i+1)*3 by
    change a + i*3 + 3 = _; omega]
  rfl

theorem record_at (xs : List Field) {i j : ℕ} (hi : i < xs.length) (hj : j < 3) :
    (rows xs)[i*3+j]'(by rw [rows_length]; omega) = xs[i].record[j]'hj := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hr : x.record.length = 3 := rfl
    simp only [rows,List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem_append_left (by omega)]
      simp
    | succ i =>
      rw [List.getElem_append_right (by omega)]
      have hi' : i < xs.length := by simpa using hi
      simp only [hr,List.getElem_cons_succ]
      simp only [show (i+1)*3+j-3 = i*3+j by omega]
      exact ih hi'

end Field

def edgeFields (e : Edge) : List Field :=
  [.raw e.tail,.raw e.head,.signed e.lower,.signed e.upper,.signed e.cost]

def fields (I : Instance) : List Field :=
  .raw I.n :: .raw I.m :: (I.edges.flatMap edgeFields ++ I.demand.map .signed)

theorem fields_length (I : Instance) (hv : I.IsValid) :
    (fields I).length = 2 + I.m*5 + I.n := by
  have h (es : List Edge) : (es.flatMap edgeFields).length = es.length * 5 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rfl
  simp only [fields,List.length_cons,List.length_append,h,List.length_map,hv.2,Instance.m]
  omega

theorem fields_total (I : Instance) : Field.total (fields I) = I.bitLength := by
  have he (es : List Edge) :
      Field.total (es.flatMap edgeFields) = (es.map Edge.bits).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons,Field.total_append,ih]
      simp [edgeFields,Field.width,Field.val,Edge.bits,add_assoc]
  have hd (ds : List ℤ) : Field.total (ds.map .signed) = (ds.map intBits).sum := by
    induction ds <;> simp_all only [List.map_cons,List.map_nil,Field.total_nil,List.sum_nil,
      Field.total_cons,List.sum_cons,Field.width,Field.val]
  rw [fields,Field.total_cons,Field.total_cons,Field.total_append,he,hd]
  simp [Instance.bitLength,Field.width,Field.val,add_assoc]

theorem fields_encode (I : Instance) :
    I.limbWidth :: Field.words I.limbWidth (fields I) = I.encode := by
  have he (es : List Edge) : (es.flatMap edgeFields).flatMap (Field.emit I.limbWidth) =
      es.flatMap (Edge.encode I.limbWidth) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]
      simp [edgeFields,Field.emit,Edge.encode,List.append_assoc]
  simp only [Field.words,fields,List.flatMap_cons,List.flatMap_append,he,Field.emit,
    List.flatMap_map,List.singleton_append,Instance.encode]

end GraphicMI.Ram
