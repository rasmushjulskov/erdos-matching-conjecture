import Erdos1020General.SectionExpand

/-! Cancellation of the self-correlation. We bound the unnormalized
covariance directly, keeping the squared test parameter explicit. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def benefit (x A y d u v w q p h : ℝ) :=
  2*w*p*(q+u*x*(A-h)) - d*x*p*(1-p) - w^2*y*v

theorem cancel_real {x A y d u v s w q p h m c z phi : ℝ} (hw : 0 ≤ w)
    (diag : 2*w*phi = 1-x)
    (cost : 2*w*(m+p*q-s*(p*h-c)+phi*z) ≤ d*x*p*(1-p)+(1-x)*z+w^2*y*v)
    (paid : u*(x*(A*p-c)) ≤ m) :
    benefit x A y d u v w q p h ≤ 2*w*(s-x*u)*(p*h-c) := by
  unfold benefit
  linarith only [cost,mul_le_mul_of_nonneg_left paid hw,congrArg (· * z) diag]

def phi (k : ℕ) := (1-1/(k:ℝ))/(2*(7/10:ℝ))
def floorC (n k r : ℕ) (g h p : ℝ) :=
  benefit (1/(k:ℝ)) (upWeight k r) (tau k r) (dropRate n r) (keep n k r)
    (variance (upWeight k r) (rate n r) g h p (4/5) (phi k)) (7/10)
    (meanCost (upWeight k r) (rate n r) g h) p h /
  (2*(7/10:ℝ)*(4/5-1/(k:ℝ)*keep n k r))

theorem cancel_pos (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    0 < 2*(7/10:ℝ)*(4/5-1/(k:ℝ)*keep n k r) := by
  have two : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hi : 1/(k:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) two
  have le : keep n k r ≤ 1 := sub_le_self _ (div_nonneg
    (mul_nonneg (rate_pos (by omega) (off_size hk (by omega) pop).2.1).le
      (up_nonneg hk (by omega))) (low_pos hk (by omega)).le)
  linarith only [hi,mul_le_of_le_one_right (by positivity : 0 ≤ 1/(k:ℝ)) le]

theorem cancel (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    floorC n k r (mean r (ind G)) (offMean r a H) (lastMean r a H) ≤ cross r a H := by
  have h := primed_cost hk hr pop ha p (4/5) (phi k) (7/10)
  dsimp only at h
  rw [primed_gap a (by omega) (off_size hk (by omega) pop).2.2, cross] at h
  rw [floorC,div_le_iff₀' (cancel_pos hk hr pop)]
  exact cancel_real (by norm_num : (0:ℝ) ≤ 7/10)
    (by unfold phi; ring : 2*(7/10:ℝ)*phi k = 1-1/(k:ℝ)) h
    (pay_corrected hk (by omega) pop ha ls p)

theorem weighted (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w * floorC n k r (mean r (ind G)) (offMean r a H) (lastMean r a H) ≤ cross r a H := by
  have pos : 0 ≤ cross r a H := sub_nonneg.mpr (c01_le a (by omega)
    (off_size hk (by omega) pop).2.2 p)
  exact (mul_le_mul_of_nonneg_left (cancel hk hr pop ha ls p) hw).trans
    (mul_le_of_le_one_left pos hw')

#print axioms cancel_real
#print axioms cancel
#print axioms weighted
end Erdos1020.Slice.Ordered.Sections
