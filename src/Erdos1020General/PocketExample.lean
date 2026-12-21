import Erdos1020General.PocketAt33
import Erdos1020General.PocketPay

/-! A hand calculation at k = r = 3. Check its scalar algebra and,
independently, apply its integer weights to the original moment rows.
No additional case of the roster is claimed here. -/
namespace Erdos1020.Pocket.Eight
open Slice.Traces.Moments At33

theorem determinant {z : ℝ} (lo : -(1/2 : ℝ) ≤ z) (hi : z ≤ 1) :
    9/100 ≤ 13/10 * (9/5) - ((1-4*z)/2)^2 := by
  nlinarith only [mul_nonneg (show (0 : ℝ) ≤ z + 1/2 by linarith)
    (sub_nonneg.mpr hi)]

theorem far_bound {g h e d : ℝ} (hp : 0 < h) (he : e = g - h)
    (hg : 23*g = 13+10*e) (balance : 13*(1-g) = 10*h)
    (pairs : 5*h*(g-1/2) ≤ 3*d)
    (band : 4*d ≤ 13/10*(g*(1-g)) + h*(1-g) + h*(1-h)) :
    e ≤ 3/7 := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [pairs,band,congrArg (fun x => h*x) he,
    congrArg (fun x => h*x) hg,congrArg (fun x => g*x) balance]

theorem constant (e : ℝ) :
    6900*(13/69)*((1-e)*(3-7*e)) +
      3094*(e-67/140) + 9100*((e-67/140)*(61/100-e)) = -949/4 := by ring

def factors : List Factor := [
  .pair 16 8970 (-20700) 12420,
  .pair 19 13455 3450 18630,
  .pair 22 13455 31050 18630,
  .single 1853 6 24000,
  .single 2026 3 3094,
  .single 2038 3 9100]

def data : List Vector :=
  [v16, v17, v18, v19, v20, v21, v22, v23, v24, v1853, v2026, v2038]

theorem rows : Reads 2 3 .far (cols 2) (orders factors) data :=
  .cons row16 (.cons row17 (.cons row18 (
  .cons row19 (.cons row20 (.cons row21 (
  .cons row22 (.cons row23 (.cons row24 (
  .cons row1853 (.cons row2026 (.cons row2038 (
  .nil))))))))))))

theorem signs : good 2 .far factors = true := by decide +kernel

theorem score : finish (orders factors) data = [(0,-949/4)] := by decide +kernel

theorem excluded {u : Setup (3*3-1) 2 3} : ¬ Admissible u .far :=
  excludes (by decide) (by decide) rows signs score (by decide +kernel)

#print axioms determinant
#print axioms far_bound
#print axioms constant
#print axioms signs
#print axioms score
#print axioms excluded
end Erdos1020.Pocket.Eight
