import Erdos1020General.SectionInterval

/-! Read successive closed rank intervals. The next interval starts one rank
after the previous upper bound, and the final right endpoint is prescribed. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

abbrev Step := ℕ × Hint

def runs (k j : ℕ) (last : Hint) : List Step → ℕ → Bool
  | [], i => intervalCheck k i j last
  | (u,h)::xs, i => intervalCheck k i u h && runs k j last xs (u+1)

theorem runs_ok {k i j : ℕ} {last : Hint} {l : List Step} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (ok : runs k j last l i = true) : Covers k i j := by
  induction l generalizing i with
  | nil => exact covered hk hi ok
  | cons p tail ih =>
    obtain ⟨u,h⟩ := p
    rw [runs,Bool.and_eq_true] at ok
    exact (covered hk hi ok.1).join (ih (by omega) ok.2)

#print axioms runs_ok
end Erdos1020.Slice.Ordered.Sections
