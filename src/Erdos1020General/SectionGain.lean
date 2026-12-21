import Erdos1020General.SectionDefect

/-! Eliminate the remaining disjoint self-product using the full spectral
square. Its price for the deletion gap uses the same variance saving. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces

theorem W_gap (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n) (G : Family n) (H : Row n → ℝ) :
    let W := nested (r-1) H
    let V := gapField r G H
    let h := mean (r-1) H
    let A := upWeight k r
    let U := slack k r G H
    h^2 - ip r W (K r univ W) = rate n r *
      (lowWeight (k+1) r * (ip r W U - A*ip r V U -
       avgSlack k r G H * (h-A*excess r G H)) + A^2 * ip r (D r V) V) := by
  let W := nested (r-1) H
  let V := gapField r G H
  have b := gap_ip hk hr G H W
  have e := gap_ip hk hr G H V
  have h := D_pair hr hn W W
  have l : mean r W = mean (r-1) H := lower_identity hn.le H
  have v : mean r V = excess r G H := gap_mean hn.le G H
  have sym : ip r (K r univ W) W = ip r W (K r univ W) := comm _ _ _
  rw [sym,l] at h
  change ip r (D r W) W = _ at b
  change ip r (D r W) V = _ at e
  rw [D_symmetric hr hn V W,l] at b
  rw [v] at e
  dsimp only
  rw [sq,← h,b,e]
  ring

theorem V_price (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (p : OnLine (k+1) r G H) :
    let c := lo r (n-r)
    let e := excess r G H
    let V := gapField r G H
    (ip r (D r V) (D r V)-c*(1-e)*(e-saving k r (mean (r-1) H))) / (1-c) ≤
      ip r (D r V) V := by
  have a := (off_size hk (by omega) pop).2.1
  have e := all_square hk hr pop (gapField r G H)
  dsimp only at e ⊢
  rw [V_square (by omega) a.le p.toPair] at e
  have pos : 0 < 1-lo r (n-r) := by linarith only [lo_bound hk hr pop,x_half hk]
  rw [div_le_iff₀ pos]
  linarith only [e,mul_le_mul_of_nonneg_left (defect_lower hk hr pop p) (lo_nonneg r (n-r))]

theorem theta_pos (hk : 2 ≤ k) (hr : 3 ≤ r) : 0 ≤ theta k r := by
  have u := up_nonneg hk (by omega : 2 ≤ r)
  have l := low_pos hk (by omega : 2 ≤ r)
  have h : R r ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.sub_le r 1) (Nat.cast_nonneg _)
  exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right l.le h).trans (sub_nonneg.mp u)))
    (divisor hk _).le

theorem W_paid (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (p : OnLine (k+1) r G H) :
    let W := nested (r-1) H
    let V := gapField r G H
    let h := mean (r-1) H
    let e := excess r G H
    let A := upWeight k r
    let U := slack k r G H
    let c := lo r (n-r)
    rate n r * (lowWeight (k+1) r * (ip r W U - A*ip r V U -
       avgSlack k r G H * (h-A*e)) +
      A^2 * ((ip r (D r V) (D r V)-c*(1-e)*(e-saving k r h))/(1-c))) ≤
    h^2 - ip r W (K r univ W) := by
  have hn := (off_size hk (by omega) pop).2.1
  dsimp only
  rw [W_gap hk (by omega) hn G H]
  apply mul_le_mul_of_nonneg_left _ (rate_pos (by omega) hn).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (V_price hk hr pop p) (sq_nonneg _))

#print axioms W_gap
#print axioms V_price
#print axioms W_paid
end Erdos1020.Slice.Ordered.Sections
