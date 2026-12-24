import Erdos1020General.LowLineCut
import Erdos1020General.StampFourLowBridge

/-! A certificate for every rank at the matching parameter three discharges all pieces
of the roster on that line. -/

namespace Erdos1020.LowLine
open Symbolic Slice.Traces.Moments Dyad Erdos1020.Domains Stamp Stamp.Dispatch.Link

/-- The low region is empty for the matching parameter three and every rank. -/
structure Third : Prop where
  strict : ∀ r, 3 ≤ r → Strict 3 r .low Archive.FromFourLow.layout

namespace Third

theorem fixed (R : Third) (r : ℕ) : Pocket.Done .low (.fixed 3 r) :=
  FourLow.done rfl fun {i j} _ hj h => by
    obtain ⟨rfl,rfl⟩ := h
    exact R.strict _ hj

theorem vertical (R : Third) (y : Span) : Pocket.Done .low (.vertical 3 y) :=
  FourLow.done rfl fun {i j} _ hj h => by
    obtain ⟨-,rfl,-⟩ := h
    exact R.strict _ hj

theorem done (R : Third) : ∀ {p : Spot}, Row.holds 3 p = true → Pocket.Done .low p
  | .fixed i r, h => by rw [Nat.eq_of_beq_eq_true h]; exact R.fixed r
  | .vertical i y, h => by rw [Nat.eq_of_beq_eq_true h]; exact R.vertical y

/-- Every admissible state at the matching parameter three avoids the low region. -/
theorem excluded (R : Third) {r : ℕ} (hr : 3 ≤ r) (u : Setup ((3+1)*r-1) 3 r) : ¬ Admissible u .low :=
  R.fixed r 3 r (by omega) hr ⟨rfl,rfl⟩ u

/-- The pieces of the low region at the matching parameter three. -/
def out : Region → Spot → Bool
  | .low, p => Row.holds 3 p
  | _, _ => false

theorem empty (R : Third) : Empty out := by
  intro z p h
  cases z <;> simp only [out,Bool.false_eq_true] at h
  exact R.done h

end Third

#print axioms Third.done
#print axioms Third.excluded
#print axioms Third.empty
end Erdos1020.LowLine
