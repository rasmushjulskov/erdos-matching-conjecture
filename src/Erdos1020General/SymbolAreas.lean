import Erdos1020General.SymbolIndex

/-! Compute the rational functions once in each of the 35 presentations. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def sample : Wire.Area → ℕ × ℕ
  | .four => (2,3)
  | .grid => (4,3)
  | .x => (24,3)
  | .y => (4,24)
  | .corner => (24,24)

def presentation (a : Wire.Area) (z : Region) :=
  indexed (sample a).1 (sample a).2 z

theorem sample_eq (a : Wire.Area) : Wire.area (sample a).1 (sample a).2 = a := by
  cases a <;> rfl

theorem patterns {p q : ℕ} (e : Wire.area m r = Wire.area p q) :
    (m+1 ≤ 4) = (p+1 ≤ 4) ∧ (25 ≤ m+1 ∧ 24 ≤ r) = (25 ≤ p+1 ∧ 24 ≤ q) := by
  constructor
  · have g := Wire.area_four (m := m) (r := r)
    rw [e,Wire.area_four] at g
    apply propext; omega
  rw [propext Wire.area_corner.symm,e,Wire.area_corner]

theorem same_fees {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    fees (m+1) r z = fees (p+1) q z := by
  obtain ⟨a,b⟩ := patterns e
  cases z <;> simp only [fees,a,b]

theorem same_products {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    products (m+1) z = products (p+1) z := by
  simp only [products,sequence,(patterns e).1]

theorem same_table {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    table m r z = table p q z := by
  simp only [table,Tape.matrix,Tape.supplement,e,column,wordAt,same_products e,
    (patterns e).1,same_fees e]

theorem same_indexed {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    indexed m r z = indexed p q z := by
  rw [indexed,indexed,same_table e]
  simp only [columns,same_products e]

theorem presentation_eq (m r : ℕ) (z : Region) :
    presentation (Wire.area m r) z = indexed m r z :=
  same_indexed (sample_eq _) z

theorem presentation_ok {l : List Line} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : presentation (Wire.area m r) z = some l) (f : Key → ℝ) :
    l.map (score (actual m r) Gate.bank (coordinate m z f)) = program m r z f := by
  rw [presentation_eq] at h
  exact indexed_ok hm hr h f

#print axioms patterns
#print axioms same_fees
#print axioms same_indexed
#print axioms presentation_ok
end Erdos1020.Symbolic
