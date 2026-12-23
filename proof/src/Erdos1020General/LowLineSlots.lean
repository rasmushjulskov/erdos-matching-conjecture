import Erdos1020General.StampDone
import Erdos1020General.StampSavedLink

/-! A certificate for every point of a line discharges all pieces of the roster on
that line. `Pocket.Done` is the statement each entry of the queue asks for. -/

namespace Erdos1020.LowLine
open Symbolic Slice.Traces.Moments Dyad Erdos1020.Domains Stamp

/-- The low region is empty for the matching parameter `m` and every rank. -/
structure Row (m : ℕ) : Prop where
  low : 4 ≤ m
  high : m < 24
  strict : ∀ r, 3 ≤ r → Strict m r .low Archive.Low.layout

namespace Row
variable {m r : ℕ}

theorem included (R : Row m) (r : ℕ) : GridLow.included (Wire.area m r) = true := by
  have := R.low; have := R.high
  by_cases h : 24 ≤ r
  · rw [show Wire.area m r = .y by
      simp [Wire.area,h,show ¬ m ≤ 3 by omega,show ¬ 24 ≤ m by omega]]; rfl
  · rw [show Wire.area m r = .grid by
      simp [Wire.area,h,show ¬ m ≤ 3 by omega,show ¬ 24 ≤ m by omega]]; rfl

theorem fixed (R : Row m) (r : ℕ) : Pocket.Done .low (.fixed m r) :=
  GridLow.done (R.included r) fun {i j} _ hj h => by
    obtain ⟨rfl,rfl⟩ := h
    exact Archive.Low.link ▸ R.strict _ hj

theorem vertical (R : Row m) (y : Span) : Pocket.Done .low (.vertical m y) :=
  GridLow.done (R.included 24) fun {i j} _ hj h => by
    obtain ⟨-,rfl,-⟩ := h
    exact Archive.Low.link ▸ R.strict _ hj

/-- The pieces of the roster on the line. -/
def holds (m : ℕ) : Spot → Bool
  | .fixed i _ => Nat.beq i m
  | .vertical i _ => Nat.beq i m
  | _ => false

theorem done (R : Row m) : ∀ {p : Spot}, holds m p = true → Pocket.Done .low p
  | .fixed i r, h => by rw [Nat.eq_of_beq_eq_true h]; exact R.fixed r
  | .vertical i y, h => by rw [Nat.eq_of_beq_eq_true h]; exact R.vertical y

/-- Every admissible state at the matching parameter `m` avoids the low region. -/
theorem excluded (R : Row m) (hr : 3 ≤ r) (u : Setup ((m+1)*r-1) m r) : ¬ Admissible u .low := by
  have := R.low
  exact R.fixed r m r (by omega) hr ⟨rfl,rfl⟩ u

end Row

#print axioms Row.done
#print axioms Row.excluded
end Erdos1020.LowLine
