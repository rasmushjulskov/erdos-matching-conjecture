import Erdos1020General.LowLineSlots

/-! A certificate for a fixed rank and every matching parameter from 24 to 98
discharges the points and strips of the roster on that line. -/

namespace Erdos1020.LowLine
open Symbolic Slice.Traces.Moments Dyad Erdos1020.Domains Stamp

/-- The low region is empty for the rank `r` and every matching parameter from 24 to 98. -/
structure Column (r : ℕ) : Prop where
  low : 3 ≤ r
  high : r < 24
  strict : ∀ m, 24 ≤ m → m ≤ 98 → Strict m r .low Archive.Low.layout

namespace Column
variable {m r : ℕ}

theorem included (R : Column r) (h : 24 ≤ m) : GridLow.included (Wire.area m r) = true := by
  have := R.high
  rw [show Wire.area m r = .x by
    simp [Wire.area,h,show ¬ m ≤ 3 by omega,show ¬ 24 ≤ r by omega]]; rfl

theorem fixed (R : Column r) (lo : 24 ≤ m) (hi : m ≤ 98) : Pocket.Done .low (.fixed m r) :=
  GridLow.done (R.included lo) fun {i j} _ _ h => by
    obtain ⟨rfl,rfl⟩ := h
    exact Archive.Low.link ▸ R.strict _ lo hi

theorem horizontal (R : Column r) (x : Span) (hx : x.b < 99*x.a) :
    Pocket.Done .low (.horizontal r x) :=
  GridLow.done (R.included (m := 24) le_rfl) fun {i j} _ _ h => by
    obtain ⟨lo,rfl,h,-⟩ := h
    refine Archive.Low.link ▸ R.strict _ lo ?_
    by_contra c
    have : x.a*99 ≤ x.a*i := Nat.mul_le_mul_left _ (by omega)
    omega

/-- The pieces of the roster on the line. -/
def holds (r : ℕ) : Spot → Bool
  | .fixed i j => Nat.beq j r && Nat.ble 24 i && Nat.ble i 98
  | .horizontal j x => Nat.beq j r && Nat.blt x.b (99*x.a)
  | _ => false

theorem done (R : Column r) : ∀ {p : Spot}, holds r p = true → Pocket.Done .low p
  | .fixed i j, h => by
    simp only [holds,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    obtain ⟨⟨rfl,lo⟩,hi⟩ := h
    exact R.fixed lo hi
  | .horizontal j x, h => by
    simp only [holds,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
    obtain ⟨rfl,hx⟩ := h
    exact R.horizontal x hx

/-- Every admissible state at rank `r` with matching parameter from 24 to 98 avoids the low region. -/
theorem excluded (R : Column r) (lo : 24 ≤ m) (hi : m ≤ 98) (u : Setup ((m+1)*r-1) m r) :
    ¬ Admissible u .low :=
  R.fixed lo hi m r (by omega) R.low ⟨rfl,rfl⟩ u

end Column

#print axioms Column.done
#print axioms Column.excluded
end Erdos1020.LowLine
