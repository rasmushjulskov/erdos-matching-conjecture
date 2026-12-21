import Erdos1020General.TapeOutputs

/-! Apply any sound arithmetic to the full ordered list of rows. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
open Erdos1020.Domains Parameters
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- The extra scalar inequalities use the column index directly. -/
def supplement (A : Ops α) (col : ℕ → α) (m r : ℕ) (z : Region) :=
  if m+1 ≤ 4 then [] else
    (priority (marked z)).flatMap fun i =>
      let q := A.nat ((fees (m+1) r z)[i]?.getD 0)
      [A.sub q (col i), A.add q (col i)]

def matrix (A : Ops α) (col : ℕ → α) (m r : ℕ) (z : Region) :=
  let e := build A fullScript
  run A e eqRowsOut ++ run A e baseRowsOut ++
    (if marked z then run A e traceRowsOut else []) ++ supplement A col m r z ++
    run A e baseDataOut ++ (if marked z then run A e traceDataOut else [])

variable {A : Ops α} {R : α → ℝ → Prop} {f : Key → ℝ} {col : ℕ → α}

theorem concat {a b : List α} {c d : List β} {P : α → β → Prop}
    (h : List.Forall₂ P a c) (g : List.Forall₂ P b d) :
    List.Forall₂ P (a++b) (c++d) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem skipIf {a : List α} {b : List β} {P : α → β → Prop}
    (j : Bool) (h : List.Forall₂ P a b) :
    List.Forall₂ P (if j then a else []) (if j then b else []) := by
  cases j
  · exact .nil
  exact h

theorem supplement_ok {s : Scalar → ℝ} (h : Sound A R s f)
    (hc : ∀ i, R (col i) (coordinate m z f i)) :
    List.Forall₂ R (supplement A col m r z) (bounds m r z f) := by
  unfold supplement bounds
  split
  · exact .nil
  induction priority (marked z) with
  | nil => exact .nil
  | cons i l ih =>
    simp only [List.flatMap_cons]
    apply concat _ ih
    exact .cons (h.sub (h.nat _) (hc i)) (.cons (h.add (h.nat _) (hc i)) .nil)

theorem matrix_ok (h : Sound A R (numeric (Wire.source m r) (Wire.area m r) z) f)
    (hc : ∀ i, R (col i) (coordinate m z f i)) :
    List.Forall₂ R (matrix A col m r z) (program m r z f) := by
  exact concat (concat (concat (concat
      (concat (compiled h eqRowsOut_ok) (compiled h baseRowsOut_ok))
      (skipIf (marked z) (compiled h traceRowsOut_ok)))
      (supplement_ok h hc)) (compiled h baseDataOut_ok))
      (skipIf (marked z) (compiled h traceDataOut_ok))

#print axioms supplement_ok
#print axioms matrix_ok
end Erdos1020.Slice.Traces.Moments.Code.Tape
