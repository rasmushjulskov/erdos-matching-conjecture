import Erdos1020General.MomentSetup

/-! The exact middle interval, with only the predecessor in matching size.
No rank induction or additional obstruction data appear in Goal. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Moments

def Range (m r : ℕ) : Prop :=
  (r = 3 ∧ 49 ≤ m) ∨ (4 ≤ r ∧ r ≤ 9 ∧ 96 ≤ m) ∨
    (10 ≤ r ∧ r ≤ 23 ∧ 72 ≤ m) ∨ (24 ≤ r ∧ 64 ≤ m)

def Goal : Prop := ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Range m r → Frame m r M T → OnLine (m+1) r G H → LSStatement m r →
    eMin (m+1) r + 1/10 ≤ excess r G H → excess r G H ≤ eMin (m+1) r + 3/10 → False

theorem excluded (h : Goal) {n m r : ℕ} (b : Range m r)
    {u : Setup n m r} (a : Admissible u .middle) : False :=
  h b a.frame a.line a.previous.rows a.region.1 a.region.2.1

#print axioms excluded
end Erdos1020.Slice.LinkPrice
