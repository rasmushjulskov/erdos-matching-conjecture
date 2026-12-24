import Erdos1020General.PeakPenalty

/-! Keep the full drift correction until the two occurrences of the density have been combined. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

namespace Trial
variable (v : Trial i m r g z b a M T G H w)
include v

theorem danger : risk m r G H ≤ (1-excess r G H)*a.a := by
  have f := sub_le_sub v.d.h v.d.saved_low
  have t := mul_le_mul f v.D0 v.d.D (sub_nonneg.mpr v.d.f.pe)
  have k := mul_le_mul_of_nonneg_left t v.d.u0.le
  rw [risk,Real.sqrt_le_iff]
  refine ⟨mul_nonneg v.d.u0.le v.u.ap, ?_⟩
  rw [mul_pow,mul_assoc]
  apply k.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left v.u.asq (sq_nonneg _))
  exact le_of_eq (by ring)

theorem reduction :
    zeta n m r*excess r G H*(1-excess r G H)-xParam m*a.J*(1-excess r G H) ≤
      adjustment m r G H := by
  have t := mul_le_mul (add_le_add_right v.d.p.band.xmax 1) v.danger (Real.sqrt_nonneg _)
    (by norm_num)
  have q := mul_le_mul (add_le_add v.d.p.cap v.d.Z) v.d.h v.d.e0
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) v.d.p.Zp.le))
  have p := add_le_add t (mul_le_mul_of_nonneg_right q v.d.u0.le)
  have rs : 0 ≤ risk m r G H := Real.sqrt_nonneg _
  have nn := add_nonneg
    (mul_nonneg (add_nonneg zero_le_one v.d.p.band.x.le) rs)
    (mul_nonneg (mul_nonneg (add_nonneg (premium_nn v.d.q.f.hm v.d.q.f.hr)
      (zeta_nn v.d.q.f)) v.d.e0) v.d.u0.le)
  have j := mul_le_mul (div_le_div_of_nonneg_right (v.d.p.band.scale v.d.q.f.ground)
    (by norm_num : (0:ℝ) ≤ 2)) p nn
    (div_nonneg (mul_nonneg v.d.p.band.x.le v.d.c0) (by norm_num))
  apply sub_le_sub_left
  apply j.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v.u.jl v.d.p.band.x.le) v.d.u0.le)
  exact le_of_eq (by ring)

theorem norm_pos : 0 ≤ 1-z.y*b.eh := by
  have h := mul_le_of_le_one_left (v.d.f.e0.trans v.d.f.e2) (v.d.p.y1.trans (by norm_num))
  exact sub_nonneg.mpr (h.trans v.d.f.e1.le)

theorem sums {t : ℝ} (h : g.R ≤ t) :
    1-z.y*b.eh ≤ 1-excess r G H+t*excess r G H := by
  have g := mul_le_mul_of_nonneg_left v.d.h v.d.p.yp.le
  rw [v.d.p.cut.y] at g ⊢
  linarith only [g,mul_le_mul_of_nonneg_right h v.d.e0]

end Trial

end Test

#print axioms Test.Trial.danger
#print axioms Test.Trial.reduction
#print axioms Test.Trial.sums
end Erdos1020.Slice.Traces.Peak
