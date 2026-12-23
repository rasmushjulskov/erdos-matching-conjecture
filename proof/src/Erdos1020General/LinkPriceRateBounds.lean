import Erdos1020General.LinkPriceTariff
import Erdos1020General.LinkPriceNoise

/-! Free-slice rates and insertion guards uniformly in the chosen band. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}
variable {c : LineData ℝ} {P : ℝ}
variable {u : Tariff ℝ}

def Axis.lip {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α] [OfNat α 4] [OfNat α 27] [OfNat α 100] (z : Axis α) := (z.L/2+(1-z.l)/(4*z.l))/z.l

theorem upper_multiplier {a b k : ℝ} (l : a ≤ b) (hi : b < 1) (g : 1 ≤ k) :
    (1-k*b)/(1-b) ≤ (1-k*a)/(1-a) := by
  apply (div_le_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr (l.trans_lt hi))).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr g)]

namespace Place
variable (p : Place m r z)
include p

theorem lam_floor : z.l ≤ lam m r := by
  have t := upper_multiplier p.yhi (p.y1.trans_lt (by norm_num)) (by norm_num : (1:ℝ) ≤ 2)
  have w : 0 ≤ (1-2*(1/(r:ℝ)))/(1-1/(r:ℝ)) :=
    div_nonneg (second_pos p.hr).le (sub_nonneg.mpr (p.yhi.trans (p.y1.trans (by norm_num))))
  rw [lam,R_eq p.hr,Axis.l,Axis.R,mul_div_right_comm,mul_div_right_comm _ (gap m r)]
  exact mul_le_mul t p.d p.d0.le w

theorem lam_upper : lam m r ≤ z.L := by
  have t := upper_multiplier p.ylo (p.yhi.trans_lt (p.y1.trans_lt (by norm_num))) (by norm_num : (1:ℝ) ≤ 2)
  rw [lam,R_eq p.hr]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (second_pos p.hr).le p.du)
    (sub_nonneg.mpr (p.yhi.trans (p.y1.trans (by norm_num))))).trans t

theorem lam2_upper : lam₂ m r ≤ z.L₂ := by
  have t := upper_multiplier p.ylo (p.yhi.trans_lt (p.y1.trans_lt (by norm_num))) (by norm_num : (1:ℝ) ≤ 3)
  have d : gap2 m r ≤ 1 := sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) p.pos.le) (by positivity))
  have g : 0 ≤ 1-3*(1/(r:ℝ)) := by linarith only [p.yhi,p.y1]
  rw [lam₂,R_eq p.hr]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right g d)
    (sub_nonneg.mpr (p.yhi.trans (p.y1.trans (by norm_num))))).trans t

theorem gain_upper : gain m r ≤ z.K := by
  have w := (sub_le_sub_left p.x 1).trans
    (le_mul_of_one_le_left (sub_nonneg.mpr (p.x.trans p.xp1.le)) (width_ge m p.hr))
  exact div_le_div₀ p.Up.le ((mul_le_of_le_one_right p.R0.le p.du).trans p.Rhi) p.xgap w

theorem cover (t : GoodTariff z b u) : Cover m r u.C u.H := by
  have h := p.hm2
  have hr := p.hr
  have epi : z.Y*z.E ≤ eMin m r :=
    mul_le_mul p.ylo (p.emin.trans (lower_drop h (by omega))) p.ep.le (by positivity)
  have f : lowWeight m r/lowWeight (m+1) r ≤ 1+z.x2 := by
    have d := p.epsilon_one 0
    change (lowWeight m r-lowWeight (m+1) r)/lowWeight (m+1) r ≤ _ at d
    rw [sub_div,div_self p.bpos.ne'] at d
    have y : xParam m^2 ≤ z.x2 := (pow_le_pow_left₀ p.pos.le p.x 2).trans_eq (sq _)
    linarith only [d,y]
  have z₁ : 0 ≤ 1-z.Y*z.E := sub_nonneg.mpr
    ((mul_le_of_le_one_left p.ep.le (p.ys.trans (p.y1.trans (by norm_num)))).trans
      (p.eu.trans p.e1.le))
  have g := mul_pos p.dg (div_pos p.big p.bpos)
  have w := (mul_le_of_le_one_left (div_pos p.big p.bpos).le p.du).trans f
  refine ⟨?_,p.lam_upper.trans (t.hh.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left p.x 1) t.hp.le))⟩
  apply le_trans _ (t.ch.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left p.x 1) t.cp.le))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left epi 1) g.le).trans (mul_le_mul_of_nonneg_right w z₁)

theorem lip (t : GoodTariff z b u) : noiseRate (lam m r) ≤ lam m r*z.lip := by
  have l := t.l.trans_le p.lam_floor
  have y := sub_nonneg.mpr (p.lam_floor.trans (p.lam_upper.trans t.L))
  have v := div_le_div₀ y (sub_le_sub_left p.lam_floor 1) (mul_pos (by norm_num : (0:ℝ) < 4) t.l)
    (mul_le_mul_of_nonneg_left p.lam_floor (by norm_num))
  have a := add_le_add (div_le_div_of_nonneg_right p.lam_upper (by norm_num : (0:ℝ) ≤ 2)) v
  have b₀ := div_nonneg y (mul_pos (by norm_num : (0:ℝ) < 4) t.l).le
  have r := add_nonneg (div_nonneg (t.l.le.trans t.lL) (by norm_num : (0:ℝ) ≤ 2)) b₀
  apply a.trans
  rw [Axis.lip,← mul_div_assoc,le_div_iff₀ t.l,mul_comm]
  exact mul_le_mul_of_nonneg_right p.lam_floor r

end Place

#print axioms Place.lam_floor
#print axioms Place.lam2_upper
#print axioms Place.gain_upper
#print axioms Place.cover
#print axioms Place.lip
end Erdos1020.Slice.LinkPrice
