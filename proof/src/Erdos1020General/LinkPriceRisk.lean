import Erdos1020General.LinkPricePriced

/-! Scale the variance and higher-degree error by the conditional
density. The reserve for deficient energy is kept separate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Pencil.Calc
attribute [local instance] reals
variable {M T : Row n} {z : Axis ℝ} {b : Fees ℝ} {c : LineData ℝ} {P : ℝ}
open Traces.Peak
variable {u : Tariff ℝ} {d : Burden ℝ} {o : Offer m r}

namespace Priced
variable (p : Priced m r M T G H a z b c P u d)
include p

theorem rate0 : 0 ≤ rate n r := (div_pos p.place.pos p.place.dg).le.trans_eq p.box.eqρ.symm

theorem upper_two : 1-2*(1/(r:ℝ)) ≤ 1-2*z.Y :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left p.place.ylo (by norm_num)) _

theorem short_root :
    (1-2*(1/(r:ℝ)))*Sections.R r ≤ (4*lowWeight (m+1) r*d.J)^2 := by
  have v := mul_le_mul p.upper_two p.place.Rhi p.place.R0.le
    ((second_pos p.place.hr).le.trans p.upper_two)
  exact (v.trans p.w.cdf).trans (pow_le_pow_left₀
    (mul_nonneg (mul_pos (by norm_num : (0:ℝ) < 4) p.box.bp).le p.w.j)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.place.blo (by norm_num)) p.w.j) 2)

theorem split_root :
    (1-2*(1/(r:ℝ)))/gap2 m r*d.Ds^2 ≤ d.S^2 :=
  (mul_le_mul_of_nonneg_right (div_le_div₀ ((second_pos p.place.hr).le.trans p.upper_two)
    p.upper_two p.box.d2 p.place.second) (sq_nonneg _)).trans p.w.root

theorem weight_bound : weight m r*(1+rate n r) ≤ d.dc := by
  have h := mul_le_mul (pow_le_pow_left₀ p.place.R0.le p.place.Rhi 2) p.upper_two
    (second_pos p.place.hr).le (sq_nonneg _)
  have f := (mul_le_of_le_one_right (mul_nonneg (sq_nonneg (Sections.R r))
    (second_pos p.place.hr).le) p.place.du).trans h
  have y := mul_le_mul f (add_le_add_right p.box.rhoH 1)
    (add_nonneg zero_le_one p.rate0)
    (mul_nonneg (sq_nonneg _) ((second_pos p.place.hr).le.trans p.upper_two))
  have g := mul_le_mul (pow_le_pow_left₀ p.box.d2.le p.place.second 2)
    p.place.third p.box.d3.le (sq_nonneg _)
  rw [weight,div_mul_eq_mul_div]
  exact (div_le_div₀ (mul_nonneg (mul_nonneg (sq_nonneg _)
    ((second_pos p.place.hr).le.trans p.upper_two)) (add_nonneg zero_le_one p.box.rho.le))
    y (mul_pos (pow_pos p.box.d2 _) p.box.d3) g).trans p.w.coef

theorem v0 : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq p.frame G H).le

omit p in
theorem delta0 : 0 ≤ missing m r G H u.V := le_max_left ..

theorem cost0 : 0 ≤ Peak.cost m r G H :=
  mul_nonneg (mul_nonneg (weight_nn a p.frame.hm p.frame.hr p.frame.ground)
    (add_nonneg zero_le_one p.rate0)) p.observed.d0

theorem higher_bound :
    Peak.cost m r G H ≤ d.Dh*mass (actual n m r) (excess r G H)+d.dc*missing m r G H u.V := by
  let e := excess r G H
  have v : energy m r G H+higherLoss m r G H ≤ (z.al+z.x4-z.pi z.el)*(1-e) :=
    (p.observed.ceiling p.box.g).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub (add_le_add p.box.alH p.box.x4) p.box.pi_low) p.box.ulo.le)
  have u₀ := mul_le_mul_of_nonneg_left p.box.uhi (div_pos p.t.vp p.box.u0).le
  rw [div_mul_cancel₀ _ p.box.u0.ne'] at u₀
  have s : higherLoss m r G H ≤ (z.al+z.x4-z.pi z.el-u.V/z.u)*(1-e)+missing m r G H u.V := by
    have t : u.V-energy m r G H ≤ missing m r G H u.V := le_max_right ..
    dsimp only [e] at *
    linarith only [v,t,u₀]
  apply (mul_le_mul_of_nonneg_right p.weight_bound
    (show 0 ≤ higherLoss m r G H from p.observed.d0)).trans
  apply (mul_le_mul_of_nonneg_left s p.w.dc.le).trans
  rw [mul_add,← mul_assoc]
  exact add_le_add_left ((mul_le_mul_of_nonneg_right p.w.higher p.box.ulo.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p.box.massL p.w.dh.le)) _

theorem full_bound :
    energyOff m r a G H ≤
      ((1+z.ρ)*(z.al+z.x4)/z.a₀)*mass (actual n m r) (excess r G H) := by
  have h := p.observed.ceiling p.box.g
  have v := h.trans (mul_le_mul_of_nonneg_right
    ((sub_le_self _ p.box.g.saving).trans (add_le_add p.box.alH p.box.x4)) p.box.ulo.le)
  have t := mul_le_mul (add_le_add_right p.box.rhoH 1) v
    (add_nonneg p.v0 p.observed.d0) (add_nonneg zero_le_one p.box.rho.le)
  apply (projection p.frame a G H).2.trans (t.trans _)
  have y := (p.box.alpha.le.trans (le_add_of_nonneg_right
    ((pow_nonneg p.box.g.x0.le 4).trans p.box.x4)))
  have g := div_nonneg (mul_nonneg (add_nonneg zero_le_one p.box.rho.le) y) p.box.a0.le
  exact le_trans (by rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ p.box.a0.ne']; exact le_rfl)
    (mul_le_mul_of_nonneg_left p.box.massL g)

theorem total_bound :
    energyOff m r a G H+xParam m^2*Peak.cost m r G H ≤
      d.Th*mass (actual n m r) (excess r G H)+z.x2*d.dc*missing m r G H u.V := by
  have t := mul_le_mul p.box.x2 p.higher_bound p.cost0 ((sq_nonneg _).trans p.box.x2)
  change xParam m^2*Peak.cost m r G H ≤ _ at t
  linarith only [t,p.full_bound,mul_le_mul_of_nonneg_right p.w.off p.box.mass0.le]

theorem enhanced :
    let f := actual n m r
    let x := sample m r a G H
    mass f x.e*c.base z x.e+LF m r a G H+(1-f.xi)*f.b*missing m r G H u.V ≤
      mass f x.e*P*c.ask z x.e P :=
  p.debit (mul_nonneg (mul_pos p.box.xi1 p.box.g.b0).le (delta0 (u := u)))
    (p.observed.enhanced p.box.g (p.box.budget p.fees)
      (p.t.threshold p.box p.fees p.endpt) p.v0)

end Priced

#print axioms Priced.short_root
#print axioms Priced.split_root
#print axioms Priced.weight_bound
#print axioms Priced.higher_bound
#print axioms Priced.total_bound
#print axioms Priced.enhanced
end Erdos1020.Slice.LinkPrice
