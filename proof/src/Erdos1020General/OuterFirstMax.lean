import Erdos1020General.OuterNormMax

/-! Use two independent rational balancing parameters for the first-moment loss, keeping the separate derivative correction. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Loaded
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} {q : Quota ℝ} {y : Root ℝ} (p : Loaded i m r d b w v a q y)
include p

theorem nbound :
    a.norm r ≤ (1/96*y.z₀/y.h)^2*a.V r := by
  apply p.weak.trans
  rw [div_pow,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos p.t.u.h)]
  have l := (mul_le_mul_of_nonneg_right p.t.u.h0 p.s.W.le).trans p.floor
  have x := pow_le_pow_left₀ p.s.z.x.le p.s.z.xmax 2
  have t := mul_le_mul x l (mul_nonneg (sq_nonneg _) p.s.W.le) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg y.z₀)]

theorem dbound :
    a.derivative r ≤ (1/96*y.zz*y.h₂/y.h)^2*a.V r := by
  apply p.derivative.trans
  rw [div_pow,mul_pow,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos p.t.u.h)]
  have l := (mul_le_mul_of_nonneg_right p.t.u.h0 p.s.W.le).trans p.floor
  have x := pow_le_pow_left₀ p.s.z.x.le p.s.z.xmax 2
  have t := mul_le_mul x l (mul_nonneg (sq_nonneg _) p.s.W.le) (sq_nonneg _)
  have f := mul_le_mul_of_nonneg_left p.t.u.h1
    (mul_nonneg (sq_nonneg ((1:ℝ)/96)) p.V.le)
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg y.zz),
    mul_le_mul_of_nonneg_right f (sq_nonneg y.zz)]

theorem last_loss : a.derivative r/4 ≤ (1/96)^2*y.zz^2/(2*y.v)*a.V r := by
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) p.t.u.v)]
  have x := pow_le_pow_left₀ p.s.z.x.le p.s.z.xmax 2
  have t := mul_le_mul x p.floor (mul_nonneg p.t.u.v.le p.s.W.le) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg y.zz),
    mul_le_mul_of_nonneg_right p.derivative p.t.u.v.le]

theorem first (g : ℝ) (u : y.eta+v.p' ≤ g) : a.V r-a.first r ≤ g*a.V r := by
  let c := 1/96*y.z₀/y.h
  let t := 1/96*y.zz*y.h₂/y.h
  have hc : 0 < c := div_pos (mul_pos (by norm_num) p.t.u.z) p.t.u.h
  have ht : 0 < t := div_pos (mul_pos (mul_pos (by norm_num) p.t.u.zz) p.t.u.h2) p.t.u.h
  have norm : 1/(4*c)*a.norm r ≤ c/4*a.V r := by
    refine le_trans (mul_le_mul_of_nonneg_left p.nbound
      (by positivity : 0 ≤ 1/(4*c))) ?_
    change 1/(4*c)*(c^2*a.V r) ≤ _
    exact le_of_eq (by field_simp)
  have diff : 1/(4*t)*a.derivative r ≤ t/4*a.V r := by
    refine le_trans (mul_le_mul_of_nonneg_left p.dbound
      (by positivity : 0 ≤ 1/(4*t))) ?_
    change 1/(4*t)*(t^2*a.V r) ≤ _
    exact le_of_eq (by field_simp)
  have f : inflation n (r-1)*a.V r*v.p' ≤ (1+1/96)*a.V r*v.p' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (p.s.z.thin p.h.shape).1 p.V.le) p.s.pp
  have b : 1/96*w.top+(c+t)/2+(1/96)^2*y.zz^2/(2*y.v) ≤ y.eta := by
    rw [show (c+t)/2 = 1/96*(y.z₀+y.zz*y.h₂)/(2*y.h) by
      unfold c t; have := p.t.u.h; field_simp]
    exact p.t.u.eta
  have e := mul_le_mul_of_nonneg_right (le_trans (add_le_add b (le_refl v.p')) u) p.V.le
  linarith only [Experiment.half p.h hc ht,norm,diff,p.last_loss,f,e,
    mul_le_mul_of_nonneg_right p.s.top p.V.le]

end Loaded

end Test

#print axioms Test.Loaded.nbound
#print axioms Test.Loaded.dbound
#print axioms Test.Loaded.first
end Erdos1020.Slice.Traces.Outer
