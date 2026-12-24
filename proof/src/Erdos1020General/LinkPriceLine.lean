import Erdos1020General.LinkPriceQuote
import Erdos1020General.RankError

/-! Compare the two prices on a single insertion. The flow may be
signed. Only its unshifted part is paired with the nonnegative drop.
The remaining negative shift is paid once, on the true slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces
variable {C B W a₀ q z l A k : ℝ} {P Q : ℝ → ℝ}

theorem line_cost (g : Quote C B W a₀ q z l A k P Q)
    {t F v w x e d D : ℝ} (t0 : 0 < t) (h : 0 ≤ F ∧ F ≤ 1) (u : l*w = v+q)
    (support : 0 < F → 0 ≤ x ∧ x+q ≤ C+B*w)
    (flow : D+d = t*(w-(x+q))+e) :
    F*((D+d)*(Low.Curve.retained l P Q w-Q w*(x-v))) +
      F*d*max 0 (1-P (x+q)) ≤
      F*(D+d)+k*max 0 (-D)*(F*x)+k/(4*t)*e^2 := by
  have fee := mul_nonneg (div_nonneg g.rate (by positivity : 0 ≤ 4*t)) (sq_nonneg e)
  rcases h.1.eq_or_lt with z0|z0
  · simpa only [← z0,zero_mul,mul_zero,zero_add] using fee
  obtain ⟨x0,cap⟩ := support z0
  have li := g.lip w (x+q)
  rw [abs_sub_comm (x+q)] at li
  have b := Low.error_fee (e := e) t0 g.rate (g.signs _ _ cap) li
  rw [← flow] at b
  have f := mul_nonneg z0.le b
  have s := mul_nonneg (sub_nonneg.mpr h.2) fee
  have drop := g.drop (x+q) (le_add_of_nonneg_left x0)
  rw [max_eq_right drop.1]
  have z := mul_le_mul_of_nonneg_left
    (mul_le_mul (le_max_right 0 (-D)) drop.2 drop.1 (le_max_left ..)) z0.le
  have re : Low.Curve.retained l P Q w - Q w*(x-v) =
      P (x+q) - Low.Curve.error P Q w (x+q) := by
    unfold Low.Curve.retained Low.Curve.error
    linear_combination -Q w*u
  rw [re]
  linarith only [f,s,z]

theorem line_avg {α : Type*} {S : Finset α} (ne : S.Nonempty) (L U : α → ℝ)
    {y v : ℝ} (e : avg S L = y) (f : avg S U = v) (F D t h j : ℝ) :
    (avg S fun i => F*((D+((1+t)*y-t*L i))*(h-j*(U i-v)))) =
      F*((D+y)*h+t*pairCov S L U*j) := by
  have w (i) : (D+((1+t)*y-t*L i))*(h-j*(U i-v)) =
      (D+(1+t)*y)*(h+j*v)-(D+(1+t)*y)*j*U i-t*(h+j*v)*L i+t*j*(L i*U i) := by ring
  simp only [w,avg_mul_left,avg_add,avg_sub,avg_const ne,e,f,pairCov]
  ring

theorem unpriced_avg {α : Type*} {S : Finset α} (ne : S.Nonempty) (L : α → ℝ)
    {y : ℝ} (e : avg S L = y) (F D t : ℝ) :
    (avg S fun i => F*(D+((1+t)*y-t*L i))) = F*(D+y) := by
  rw [avg_mul_left,avg_add,avg_sub,avg_const ne,avg_const ne,avg_mul_left,e]
  ring

theorem income_line (P Q : ℝ → ℝ) {v w D y b t c m V E : ℝ}
    (zw : l*w = v+q) (mean : v = D+y+b)
    (response : t*c = l*m*(V+E)) :
    Low.Curve.income l (m*V) P Q w +
        (1-Low.Curve.retained l P Q w)*b + l*m*Q w*E - (v+q) =
      ((D+q+y)*Low.Curve.retained l P Q w+t*c*Q w) - (D+q+y) := by
  have e : D+q+y = l*w-b := by linarith only [zw,mean]
  rw [e,response,← zw]
  unfold Low.Curve.income Low.Curve.retained
  ring

#print axioms line_cost
#print axioms line_avg
#print axioms income_line
end Erdos1020.Slice.LinkPrice
