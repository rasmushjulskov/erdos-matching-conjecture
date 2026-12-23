import Erdos1020General.PeakPrice

/-! The pressure upper bound for the mean negative slack through a chosen label. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {q : ℝ}

theorem paid (p : Frame m r M T) (o : Pair (m+1) r G H) (a : Fin n) (hq : 0 ≤ q) :
    0 ≤ q*lowerPrice m r*failure (r-1) a H ∧
    q*lowerPrice m r*failure (r-1) a H ≤ q*balance m r a G H := by
  have hr := p.hr
  have sy := p.within
  have nn := failure_nn a (r-1) (by omega) (by omega) (fun X => (o.range X).2)
  have nn' := failure_nn a r (by omega) (by omega) (show ∀ X, ind G X ≤ 1 by
    intro X; unfold ind; split <;> norm_num)
  have e := (debit_pos p.hm (by omega : 2 ≤ r)).1
  have h := lowerPrice_pos p
  rw [ledger p,mul_add,← mul_assoc q (lowerPrice m r)]
  exact ⟨by positivity,le_add_of_nonneg_left (by positivity)⟩

theorem upper (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (h : 0 ≤ center m r a G H) (hq : 0 ≤ q)
    (le : charge (ground a) (r-1) (minus m r a G H) ≤ q * lowerPrice m r) :
    (2*Real.sqrt (upperDebit m r*q)+center m r a G H) * need m r a G H ≤
      q*balance m r a G H +
      2*penalty m r G H * Real.sqrt (q*balance m r a G H) +
      (penalty m r G H)^2 := by
  have hr := p.hr
  have k := (debit_pos p.hm (by omega : 2 ≤ r)).1
  have v := paid p o a hq
  have b := upper_fee p o ls a (Real.sqrt (upperDebit m r*q))
  have g := parent_fee p o ls h hq le
  have bound := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v.2)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (penalty_nn p G H))
  rw [Real.sq_sqrt (mul_nonneg k.le hq)] at b
  rw [add_sq,Real.sq_sqrt v.1] at g
  have z : q*balance m r a G H = upperDebit m r*q*failure r a (ind G) +
      q*lowerPrice m r*failure (r-1) a H := by rw [ledger p]; ring
  linarith only [b,g,bound,z]

#print axioms paid
#print axioms upper
end Erdos1020.Slice.Traces.Peak
