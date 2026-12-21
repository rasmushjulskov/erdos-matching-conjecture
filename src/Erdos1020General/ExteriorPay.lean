import Erdos1020General.ExteriorSplit

/-! The two rational upper bounds in the exterior comparison. No square
roots or divisions by a variance are needed, even for zero linear part. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a b v w q t d u : ℝ}

structure Price (q t d u : ℝ) : Prop where
  pos : 0 ≤ t
  tan : 0 ≤ (d+3/5)/5
  scale : 2*8497/1000*q ≤ t^2
  lin : t + 357/100*q ≤ d
  endpt : 5/2*((d+3/5)/5)^2+963/10000 + t*(9/16)*q ≤ 3/5*u

theorem first_price : Price (1/25) (825/1000) (968/1000) (61/100) := by
  constructor <;> norm_num

theorem second_price : Price (1/20) (922/1000) (1101/1000) (69/100) := by
  constructor <;> norm_num

theorem Price.root (p : Price q t d u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sw : w ≤ q)
    (test : a^2 ≤ 8497/1000*w * (2*v^2+9/4*w^2*v)) :
    a ≤ t*(v+9/16*w^2) := by
  have g : 2*v^2 + 9/4*w^2*v ≤ 2*(v+9/16*w^2)^2 := by
    linarith only [sq_nonneg (w^2)]
  have l : 2*8497/1000*w ≤ t^2 := by linarith only [sw,p.scale]
  have z : a^2 ≤ (t*(v+9/16*w^2))^2 := by
    linarith only [test,mul_le_mul_of_nonneg_left g hw,
      mul_le_mul_of_nonneg_right l (sq_nonneg (v+9/16*w^2))]
  have pos := p.pos
  exact le_of_sq_le_sq z (by positivity)

theorem Price.pay (p : Price q t d u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sw : w ≤ q)
    (lb : 5*((d+3/5)/5)*v-3/5*b-5/2*((d+3/5)/5)^2*w-963/10000*w ≤ a)
    (ub : a ≤ t*(v+9/16*w^2)+357/100*w*v) : v-b ≤ u*w := by
  have le : t + 357/100*w ≤ d := by linarith only [p.lin,sw]
  linarith only [lb,ub,mul_le_mul_of_nonneg_right le hv,mul_le_mul_of_nonneg_right p.endpt hw,
    mul_le_mul_of_nonneg_left sw (mul_nonneg p.pos hw)]

theorem Costs.linear_bound (h : Costs r W Z) (hr : 3 ≤ r) (hn : 5*r ≤ n)
    (s : rate n r ≤ 3/29) (link : ∀ i, siteMean r W i ≤ 7/3*mean r W)
    (p : Price q t d u) (small : mean r W ≤ q) :
    linearGram r W W - linearGram r W Z ≤ u*mean r W := by
  let L := linPart r W
  let Y := split W Z L
  let v := linearGram r W W
  let w := mean r W
  let R := fun X => L X ^ 2 - v
  have hv : 0 ≤ v := nonneg _ _
  have hw : 0 ≤ w := h.range.mean_range.1
  have sq : ip r R R ≤ 2*v^2+9/4*w^2*v := centered_square hr hn s h.range link
  have test : ip r Y R ^ 2 ≤ 8497/1000*w * (2*v^2+9/4*w^2*v) :=
    (ip_cauchy r Y R).trans (mul_le_mul (h.split_square L) sq (nonneg _ _) (by positivity))
  have b := h.split_lower L p.tan
  have lr := gram_eq (by omega : 1 ≤ r) (by omega : r < n)
  rw [← lr W W,← lr W Z] at b
  apply p.pay hv hw small b
  have e : ip r Y R = ip r Y (fun X => L X ^ 2) - mean r Y*v := by
    simp only [ip,dot,R,mul_sub,avg_sub,mean,avg_mul_right]
  have t' := p.root hv hw small test
  rw [e] at t'
  have cost : mean r Y ≤ 357/100*w := h.split_mean L
  change ip r Y (fun X => L X ^ 2) ≤ t*(v+9/16*w^2)+357/100*w*v
  linarith only [t',mul_le_mul_of_nonneg_right cost hv]

#print axioms first_price
#print axioms second_price
#print axioms Costs.linear_bound
end Erdos1020.Slice.Exterior
