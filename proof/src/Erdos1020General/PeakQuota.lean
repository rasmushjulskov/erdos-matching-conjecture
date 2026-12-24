import Erdos1020General.PeakInitial

/-! The variance floor pays the second summand of the through-section quota. -/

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

theorem scale : 0 < inflation (ground w).card (r-1) := by
  have hr := v.d.q.f.hr
  have hn := v.d.q.f.within
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  exact inflation_pos (by omega) (by omega)

theorem second :
    lo r (n-r)^2*(inflation (ground w).card (r-1)*allowance m r w G H) ≤
    z.f*(1/96:ℝ)^2*g.c^2*(1+(1/96:ℝ)^2-a.s)/(g.b*g.R*g.d*a.V) *
      energy m r G H*lowerPrice m r := by
  have t := v.d.p.charge_infl v.d.q.f w
  have np := v.scale.trans_le t
  have x := sub_nonneg.mpr (v.p.su.le.trans v.d.f.sc)
  have f := (mul_le_mul_of_nonneg_left v.allowance_start v.scale.le).trans
    (mul_le_mul_of_nonneg_right t (div_nonneg x v.d.p.band.b0.le))
  have p := mul_le_mul_of_nonneg_left f (sq_nonneg (lo r (n-r)))
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lo_nonneg ..) v.d.c1 2)
    (mul_nonneg np.le (div_nonneg x v.d.p.band.b0.le))
  apply (p.trans l).trans
  have d := v.d.p.band.s.dp
  have y := v.d.p.band.e.rp
  have b₀ := v.d.p.band.b0
  have h := v.p.Vp
  have f₀ := mul_nonneg (mul_nonneg (mul_nonneg np.le (sq_nonneg (1/96:ℝ))) (sq_nonneg g.c)) x
  have c := div_nonneg f₀ (mul_nonneg (mul_nonneg (mul_nonneg b₀.le y.le) d.le) h.le)
  have k := (mul_le_mul_of_nonneg_left v.d.p.band.lower d.le).trans v.floor
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left v.v0 c) k
    (mul_nonneg d.le y.le) (mul_nonneg c v.d.v.le))
  exact le_of_eq (by field_simp)

theorem quota_bound :
    quota m r w G H ≤ (a.G*energy m r G H)*lowerPrice m r := by
  apply (add_le_add v.initial v.second).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v.p.Gp1 v.d.v.le)
    (lowerPrice_pos v.d.q.f).le

end Trial

end Test

#print axioms Test.Trial.quota_bound
end Erdos1020.Slice.Traces.Peak
