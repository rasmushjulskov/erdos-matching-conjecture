import Erdos1020General.SectionCosts

/-! The finite tests. Each lower quadratic has two positive endpoint values.
The sum of its two mixed entries can have either sign. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

def cut : ℝ := 12/25

def Quad (A B D : ℝ) : Prop :=
  0 < A ∧ 0 < D ∧ (0 < B ∨ B^2 < 4*A*D)

def Costs (a : Factors ℝ) (v : Advice ℝ) (e : ℝ) : Prop :=
  0 < a.lineMargin v e ∧ 0 < a.distMargin v e ∧ 0 < a.prodMargin v e

def End (a : Factors ℝ) (v : Advice ℝ) (e : ℝ) : Prop :=
  Quad (a.polar v e 0 0) (a.polar v e 0 1 + a.polar v e 1 0) (a.polar v e 1 1)

structure Test (a : Factors ℝ) (v : Advice ℝ) : Prop where
  w0 : 0 ≤ v.w
  w1 : v.w ≤ 1
  t : 0 < v.t
  dist : 0 < v.dist
  prod : 0 < v.prod
  theta : 0 < a.theta
  bound : 2*a.xi < 1
  c0 : 0 < a.C
  c1 : a.C < 1-a.b
  left : 0 < a.start
  right : a.start < cut
  beginLow : End a v a.start
  endLow : End a v 1
  beginTop : a.top v cut < 0
  endTop : a.top v 1 < 0
  beginPrice : Costs a v a.start
  endPrice : Costs a v cut

structure Basic (a : Factors ℝ) : Prop where
  x0 : 0 < a.x
  x1 : a.x < 1
  b0 : 0 < a.b
  b1 : 0 < 1-a.b
  B0 : 0 < a.B
  B1 : 0 < 1-a.B
  rho : 0 < a.rho
  c0 : 0 < a.c
  c1 : a.c < 1
  F : 0 < a.F
  xi : a.xi = a.x*a.theta
  ratio : a.rho/(1+a.rho) = a.x/a.F

theorem basic (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    Basic (actual n k r) := by
  have p := off_size hk (by omega) pop
  have t := Nat.mul_le_mul_right r hk
  have x : xParam k < 1 := (x_half hk).trans_lt (by norm_num)
  refine ⟨show 0 < 1/(k:ℝ) by positivity,x,low_pos (by omega) (by omega),
    up_pos (by omega) (by omega),low_pos hk (by omega),up_pos hk (by omega),
    rate_pos (by omega) p.2.1,?_,(lo_bound hk hr pop).trans_lt x,
    factor_pos _ _,rfl,rho_ratio hk hr pop⟩
  change 0 < lo r (n-r)
  rw [lo,p.1]
  exact div_pos (by exact_mod_cast (by omega : 0 < r-1))
    (by exact_mod_cast (by omega : 0 < k*r-1-1))

theorem Basic.q (d : Basic a) {e : ℝ} (he : 0 ≤ e) : 0 < a.q e := by
  have p := d.rho
  exact div_pos (add_pos_of_pos_of_nonneg d.B0
    (div_nonneg (mul_nonneg d.B1.le he) (add_pos one_pos p).le)) d.b0

theorem Basic.charge (d : Basic a) (u : Test a v) : 0 < a.charge := by
  have p : 0 < 1-a.xi := by linarith only [u.bound]
  exact div_pos (mul_pos u.theta (pow_pos d.B1 _))
    (mul_pos (mul_pos d.b0 (sub_pos.mpr d.c1)) p)

theorem Basic.size (d : Basic a) (u : Test a v) {e : ℝ}
    (he : 0 ≤ e) (hf : e < 1) : 0 < a.size e :=
  add_pos_of_pos_of_nonneg (mul_pos d.b1 (sub_pos.mpr hf)) (mul_nonneg u.c0.le he)

#print axioms Test
#print axioms basic
#print axioms Basic.q
#print axioms Basic.charge
#print axioms Basic.size
end
end Erdos1020.Slice.Ordered.Sections
