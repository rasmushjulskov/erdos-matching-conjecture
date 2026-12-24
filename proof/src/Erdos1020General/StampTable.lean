import Erdos1020General.StampOps

/-! Interpretation of all moment rows. Every successful comparison is
valid in its entire area, including both unbounded strips. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {m r : ℕ} {u : Point} {w : Frame} {z : Region}

noncomputable section

def parameters (w : Frame) (a : Wire.Area) (z : Region) (t : Scalar) : Result w :=
  Tape.fold (ops w (fun _ => lit w 0))
    (fun i => some (Sheet.fixed ⟨Poly.atom w (Power.coordinate i) 1,[]⟩))
    (argument a z t)

def arithmetic (w : Frame) (a : Wire.Area) (z : Region) :=
  ops w (parameters w a z)

theorem parameters_ok (h : Stable Gate.bank u) (w : Frame)
    (a : Wire.Area) (z : Region) (f : Key → ℝ) (t : Scalar) :
    Means u w f (parameters w a z t) (numeric u.toVars a z t) := by
  rw [← argument_eq]
  have zero : ∀ _i : Scalar, Means u w f (lit w 0) 0 :=
    fun _ => by simpa using Means.tag_ok u w f 0
  have law := Means.sound h f (args := fun _ => lit w 0) (t := fun _ => 0) zero
  apply law.single
  intro i
  simp [Means.some_iff,Ratio.eval,Poly.atom,Power.at_coordinate]

theorem arithmetic_ok (h : Wire.Safe u.toVars)
    (w : Frame) (a : Wire.Area) (z : Region) (f : Key → ℝ) :
    Tape.Sound (arithmetic w a z) (Means u w f) (numeric u.toVars a z) f :=
  Means.sound (Gate.stable h) f (parameters_ok (Gate.stable h) w a z f)

def column (w : Frame) (k : ℕ) (z : Region) (i : ℕ) : Result w :=
  some (Sheet.atom w (sorted (wordAt k z i)))

theorem column_ok (s : Point) (w : Frame) (f : Key → ℝ) (i : ℕ) :
    Means s w f (column w (m+1) z i) (coordinate m z f i) := by
  rw [column,Means.some_iff,Sheet.eval_atom,eval_sorted,coordinate,← at_decode]
  simp [decode,evalWord,Function.comp_def]

def table (w : Frame) (m r : ℕ) (z : Region) : List (Result w) :=
  Tape.matrix (arithmetic w (Wire.area m r) z) (column w (m+1) z) m r z

theorem table_ok (hm : 2 ≤ m) (hr : 3 ≤ r) (w : Frame) (z : Region) (f : Key → ℝ) :
    List.Forall₂ (Means (actual m r) w f) (table w m r z) (program m r z f) :=
  Tape.matrix_ok (arithmetic_ok (u := actual m r) (Wire.safe hm hr) w (Wire.area m r) z f)
    (column_ok _ _ _)

theorem same_table {p q : ℕ} (e : Wire.area m r = Wire.area p q) (w : Frame) (z : Region) :
    table w m r z = table w p q z := by
  simp only [table,Tape.matrix,Tape.supplement,e,column,wordAt,same_products e,
    (patterns e).1,same_fees e]

def bulk : Frame := ⟨17,22,7,5⟩
def markedFrame : Frame := ⟨25,35,7,5⟩

end
#print axioms table_ok
#print axioms same_table
end Erdos1020.Stamp
