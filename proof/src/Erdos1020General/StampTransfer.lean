import Erdos1020General.StampUnused
import Erdos1020General.StampSplit

/-! A single grid calculation also applies to every low horizontal and
vertical strip. Only the numerical evaluations of the hints differ. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {m r : ℕ} {a : Wire.Area}

theorem matrix_strip (hm : 2 ≤ m) (hr : 3 ≤ r)
    (e : Wire.area m r = .x ∨ Wire.area m r = .y) (w : Frame) (f : Key → ℝ) :
    List.Forall₂ (Means (actual m r) w f)
      (Tape.matrix (arithmetic w .grid .low) (column w (m+1) .low) m r .low)
      (program m r .low f) := by
  have h := arithmetic_ok (u := actual m r) (Wire.safe hm hr) w .grid .low f
  have one := Tape.compiled h Tape.eqRowsOut_ok
  have two := Tape.compiled h Tape.baseRowsOut_ok
  have three := Tape.compiled h Tape.baseDataOut_ok
  rw [same_group _ e f eq_only] at one
  rw [same_group _ e f rows_only] at two
  rw [same_group _ e f data_only] at three
  have more := Tape.supplement_ok (z := .low) (m := m) (r := r)
    (col := column w (m+1) .low) h (column_ok _ _ _)
  simp only [Tape.matrix,program,show marked .low = false from rfl,Bool.false_eq_true,
    ↓reduceIte,List.append_nil]
  exact Tape.concat (Tape.concat (Tape.concat one two) more) three

theorem reuse_grid (e : a = .x ∨ a = .y) : Reuse .grid a .low := by
  intro m r hm hr he
  have branch : Wire.area m r = .x ∨ Wire.area m r = .y := by rwa [he]
  have no : Wire.area m r ≠ .four := by rcases branch with h|h <;> simp [h]
  have nc : Wire.area m r ≠ .corner := by rcases branch with h|h <;> simp [h]
  have u : (m+1 ≤ 4) = ((sample .grid).1+1 ≤ 4) := by
    rw [ne_eq,Wire.area_four] at no
    apply propext
    change (m+1 ≤ 4) ↔ (4+1 ≤ 4)
    omega
  have v : (25 ≤ m+1 ∧ 24 ≤ r) = (25 ≤ (sample .grid).1+1 ∧ 24 ≤ (sample .grid).2) := by
    rw [ne_eq,Wire.area_corner] at nc
    apply propext
    change (25 ≤ m+1 ∧ 24 ≤ r) ↔ (25 ≤ 4+1 ∧ 24 ≤ 3)
    omega
  have cols : products (m+1) .low = products ((sample .grid).1+1) .low := by
    simp only [products,Symbolic.sequence,u]
  have costs : fees (m+1) r .low = fees ((sample .grid).1+1) (sample .grid).2 .low := by
    simp only [fees,u,v]
  refine ⟨cols,?_⟩
  intro w f
  have h := matrix_strip hm hr branch w f
  have same :
      table w (sample .grid).1 (sample .grid).2 .low =
      Tape.matrix (arithmetic w .grid .low) (column w (m+1) .low) m r .low := by
    simp only [table,sample_eq,Tape.matrix,Tape.supplement,u,column,wordAt,cols,costs]
  rw [same]
  exact h

theorem strip {n k b : ℕ} {p : Palette} {c : Print.Columns}
    (h : Span .grid .low (Print.palette b p) (Print.source c) 0 n k)
    (len : n = size .grid .low) (count : k = (Pocket.Fast.unpack (Print.source c)).length)
    (e : a = .x ∨ a = .y) :
    Aligned a .low (Print.layout b p c) := by
  rw [← Print.address b p c] at h count
  exact h.transfer (reuse_grid e) (Print.price b p c) len count

#print axioms matrix_strip
#print axioms reuse_grid
#print axioms strip
end Erdos1020.Stamp
