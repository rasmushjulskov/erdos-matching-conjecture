import Erdos1020General.SignWitnessParts

/-! A failed signed constant term is decisive. All other terms, including
the charges on the original error radii, are nonnegative. -/

namespace Erdos1020.Slice.SignWitness
open Traces.Moments Erdos1020.Domains

theorem charge_nonnegative (n : ℕ) (w : ℕ → Z) (l : ℕ) (v : Z) {i : ℕ} (hi : 0 < i)
    (b : ℕ) (a : Col) : 0 ≤ (charge n w l v i b a).val := by
  simp [charge,hi.ne',Z.val,Z.add]
  positivity

theorem scan_nonnegative (n : ℕ) (w : ℕ → Z) (l : ℕ) (v : Z) {i : ℕ} (hi : 0 < i)
    (bs : List ℕ) (a : Table) : 0 ≤ (scan (charge n w l v) i a bs).val := by
  induction bs generalizing i a with
  | nil => simp [scan]
  | cons b bs ih =>
    rw [scan,Z.val_add]
    exact add_nonneg (charge_nonnegative _ _ _ _ hi _ _) (ih (by omega) _)

namespace Data

def headCost (d : Data) (k r : ℕ) (z : Region) :=
  let n := height k z
  charge n d.w (divisor k r z) (residual n d.w (atCol d.a 4)) 0
    ((fees k r z).headD 0) (d.a.headD [])

theorem fails {d : Data} {k r : ℕ} {z : Region} (h : (d.headCost k r z).negative = false) :
    d.check k r z = false := by
  suffices v : 0 ≤ (d.total k r z).val by
    have e : (d.total k r z).negative ≠ true := fun u => (Z.negative_iff _ |>.mp u).not_ge v
    simp [check,e]
  have u : 0 ≤ (d.headCost k r z).val := by
    exact le_of_not_gt fun t => Bool.false_ne_true (h.symm.trans ((Z.negative_iff _).mpr t))
  simp only [total,upper]
  unfold headCost at u
  cases eq : fees k r z with
  | nil => simp [scan]
  | cons b bs =>
    rw [scan,Z.val_add]
    rw [eq] at u
    exact add_nonneg u (scan_nonnegative _ _ _ _ (by decide) _ _)

#print axioms fails

end Data
end Erdos1020.Slice.SignWitness
