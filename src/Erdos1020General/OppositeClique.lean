import Erdos1020General.OppositeSlack

/-! Numerical restriction on the excess at three rows.
After cancelling 1-e the comparison is affine in e. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ}

def excessTest (b y e : ℝ) :=
  let d := 1/2-b
  let m := 1/2+d*(1-e)
  (3-2*y)/8*e+(1-(1-y)*(1-y/2))*(1-b)*(1-(1-b)*(1-e))/4+
    ((2-y)*m-d*e)*d-(1-b)*b

theorem violates {e : ℝ} (hr : 3 ≤ r) (he : 13/25 ≤ e) :
    0 < excessTest (lowWeight 3 r) (1/(r:ℝ)) e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le he
  rw [Weights.three_eq]
  dsimp only [excessTest]
  push_cast
  field_simp
  ring_nf
  positivity

theorem excess_pos (p : Pair 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    0 ≤ excess r G H := by
  rw [← gap_mean (by omega : r ≤ n)]
  exact (avg_range (p.gap_prob (by omega))).1

theorem limit_formula (p : OnLine 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let b := lowWeight 3 r
    let y := 1/(r:ℝ)
    let e := excess r G H
    Pay b y e - varLimit n 2 r e (mean (r-1) H) = excessTest b y e * (1-e) := by
  have t : 2 ≤ r := by omega
  dsimp only [varLimit,excessTest,Pay]
  rw [Weights.two_eq t,lift_eq (k := 2) le_rfl t pop,p.densities.2,upWeight]
  norm_num only [xParam,Nat.cast_ofNat]
  ring

theorem clique (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    excess r G H < 13/25 ∧ 33/125 < mean (r-1) H := by
  have u := sub_pos.mpr (p.nontrivial (by decide) (by omega)).1
  have a := sub_nonpos.mpr (pay_tests p.toOnLine hr pop).1
  rw [limit_formula p.toOnLine hr pop] at a
  have h : excess r G H < 13/25 := lt_of_not_ge fun he =>
    (not_lt_of_ge a) (mul_pos (violates hr he) u)
  refine ⟨h,?_⟩
  rw [p.densities.2,upWeight]
  have b := (Weights.four_bounds hr).2.1
  linarith only [h,mul_le_mul_of_nonneg_right b u.le]

theorem light (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    varLimit n 2 r (excess r G H) (mean (r-1) H) ≤ (1-excess r G H)/4 := by
  have t : 2 ≤ r := by omega
  obtain ⟨e,h⟩ := p.nontrivial (by decide) t
  have y : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have f : 0 ≤ 1-liftFactor n r := by
    rw [lift_eq (k := 2) le_rfl t pop]
    norm_num only [xParam,Nat.cast_ofNat]
    nlinarith only [y,(show (0:ℝ) ≤ 1/r by positivity),
      mul_nonneg (show (0:ℝ) ≤ 1/r by positivity)
        (sub_nonneg.mpr (by linarith only [y] : 1/(r:ℝ) ≤ 1))]
  have q : 0 ≤ 1-mean (r-1) H := sub_nonneg.mpr (avg_range fun Y _ => p.range Y).2
  have pos := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (lowWeight 2 r)) f) h.le) q
  dsimp only [varLimit]
  refine (sub_le_self _ pos).trans ?_
  rw [Weights.two_eq t]
  linarith only [sq_nonneg ((1/2-lowWeight 3 r)*(1-excess r G H))]

#print axioms clique
#print axioms light
end Erdos1020.Slice.Ordered
