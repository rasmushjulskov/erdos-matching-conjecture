import Erdos1020General.NodeSampling

/-! The tested numbers control the moment, linear and square charges. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
open Low.Test Peak.Test
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {i : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {w : Piece ℝ} {p : Data}

/-! Upper bounds for the reciprocal sums at the origin. -/
structure Values (p : Data) (k : ℕ) (w : Piece ℝ) : Prop where
  P : p.a*p.phi k 0 ≤ w.P
  E : p.eta k ≤ w.E
  l : p.kl k 0 ≤ w.l
  r : p.kr k 0 ≤ w.r
  T : p.R k 0 ≤ w.T0
  W : p.twicePair k 0 ≤ w.W

namespace Cell
variable (c : Cell i m r g z b w p M T G H) (e : Errors g z b w) (v : Values p k w)

theorem pair0 (p : Data) (k : ℕ) : 0 ≤ p.twicePair k 0 := by
  refine (p.dd_pos k ?_).le
  have l := p.left (le_refl (0:ℝ))
  have r := p.right (le_refl (0:ℝ))
  simp only [Data.Good,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl)
  · exact l
  · exact l
  · exact r
  · exact r

include c e v

theorem tk : p.T k 0 ≤ w.T := by
  have t : p.T k 0 = p.R k 0+p.d*p.twicePair k 0 := by
    rw [Data.T,p.theta_zero,zero_add]; rfl
  rw [t]
  exact (add_le_add v.T (mul_le_mul c.dhi v.W (pair0 p k) c.s.dl)).trans e.h0

theorem beta : p.beta k 0 ≤ w.be := by
  have cp := c.cp
  have dp := p.dp
  have dh := c.dhi
  have dl : 0 < w.dl := dp.trans_le dh
  have rb : w.r ≤ w.be := by
    refine le_of_mul_le_mul_right ?_ (add_pos cp dl)
    linarith only [e.h2,mul_le_mul_of_nonneg_left e.h1 dl.le]
  rw [p.beta_zero,div_le_iff₀ p.bp,Data.B,c.C]
  have a := mul_le_mul_of_nonneg_left v.l dp.le
  have b := mul_le_mul_of_nonneg_left v.r cp.le
  refine (add_le_add a b).trans ?_
  refine le_of_mul_le_mul_left ?_ dl
  have t := mul_le_mul_of_nonneg_left e.h2 dp.le
  have u := mul_nonneg (mul_nonneg (sub_nonneg.mpr dh) cp.le) (sub_nonneg.mpr rb)
  linarith only [t,u]

omit v in
theorem top_low : max p.κ 0 ≤ w.kp := max_le (c.kap_high.trans e.h3) c.s.kp
omit v in
theorem wide : width p ≤ w.om := by
  rw [width,← max_add_add_left,Data.κ,c.C,add_zero,add_sub_cancel]
  exact max_le e.h17 (c.dhi.trans e.h18)
omit v in
theorem kap_abs : |p.κ| ≤ w.km :=
  abs_le.mpr ⟨by linarith only [c.kap_low,e.h6],c.kap_high.trans e.h7⟩

theorem expense_le : expense p k m r (w.c+drift m r w.c) ≤ w.K := by
  have x0 := c.x0
  have x1 := c.x1
  have t0 := (p.Tpos k (le_refl (0:ℝ))).le
  have tk := c.tk e v
  have kap := c.top_low e
  have xm : 0 < 1-xParam m := by linarith only [x1]
  have f1 : xParam m/(1-xParam m) ≤ 1/95 := by rw [div_le_iff₀ xm]; linarith only [x1]
  have f0 : 0 ≤ xParam m/(1-xParam m) := (div_pos x0 xm).le
  have f2 : (1+xParam m^2)/(1-xParam m) ≤ (1+(1/96)^2)/(1-1/96) :=
    div_le_div₀ (by norm_num) (by linarith only [pow_le_pow_left₀ x0.le x1 2]) (by norm_num)
      (by linarith only [x1])
  have f3 : 0 ≤ (1+xParam m^2)/(1-xParam m) := by positivity
  have s : w.c+drift m r w.c ≤ w.c*z.N := by
    rw [drift_eq]
    exact (le_of_eq (by rw [Ordered.Sections.factor,remR,xParam]; ring)).trans
      (mul_le_mul_of_nonneg_left c.d.p.N c.c0)
  have a0 := p.ap.le
  have a1 := c.ahi
  have C0 := c.cp.le
  have q : 2*max p.κ 0+(w.c+drift m r w.c) ≤ 2*w.kp+w.c*z.N := by
    linarith only [kap,s]
  have q0 : 0 ≤ 2*max p.κ 0+(w.c+drift m r w.c) :=
    add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (add_nonneg c.c0 c.drift0)
  have h1 := mul_le_mul q tk t0 (q0.trans q)
  unfold expense Data.K
  rw [c.C]
  refine (add_le_add h1 le_rfl).trans ?_
  rw [← le_sub_iff_add_le']
  have aC : p.a+w.C ≤ w.th+w.C := by linarith only [a1]
  have aC0 : 0 ≤ p.a+w.C := add_nonneg a0 C0
  apply max_le
  · have u : 9*p.a+(9+xParam m/(1-xParam m))*(p.a+w.C)+(1+xParam m^2)/(1-xParam m) ≤
        9*w.th+(9+1/95)*(w.th+w.C)+(1+(1/96)^2)/(1-1/96) := by
      have := mul_le_mul (add_le_add_right f1 9) aC aC0 (by norm_num)
      linarith only [this,f2,a1]
    have u0 : 0 ≤ 9*p.a+(9+xParam m/(1-xParam m))*(p.a+w.C)+(1+xParam m^2)/(1-xParam m) := by
      positivity
    have := mul_le_mul u tk t0 (u0.trans u)
    linarith only [this,e.h4]
  · have := mul_le_mul aC tk t0 (aC0.trans aC)
    linarith only [this,v.l,e.h5]

/-! Every charge carries one factor of the reciprocal matching parameter. -/
omit e v in
theorem odds_share : odds m r*share m r ≤ xParam m*g.U ∧ 0 ≤ odds m r*share m r := by
  have hr := c.d.q.f.hr
  have y0 : (0:ℝ) < 1/r := by have : 0 < r := by omega
                              positivity
  have n0 : 0 < normF m r := one_pos.trans_le (Low.factor_one m r)
  have l0 := c.d.p.band.l0
  have eq : odds m r*share m r = xParam m*(inclusion m r/normF m r) := by
    rw [odds,Low.failure hr,share]
    have : (r:ℝ) ≠ 0 := by have : 0 < r := by omega
                           positivity
    field_simp
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left ((div_le_self l0.le (Low.factor_one m r)).trans
    c.d.p.band.high_l) c.x0.le,mul_nonneg c.x0.le (div_pos l0 n0).le⟩

omit e v in
theorem middle : (((r-1:ℕ):ℝ)/n*sums m r 2 G H) ≤ g.U*z.f*w.M ∧
    0 ≤ ((r-1:ℕ):ℝ)/n*sums m r 2 G H := by
  have f := c.d.q.f
  have hr := f.hr
  have eq : ((r-1:ℕ):ℝ)/n*sums m r 2 G H = remR r*inflation n r*energy m r G H := by
    have s := spread_eq (G := G) (H := H) f
    unfold spreadSq at s
    rw [div_mul_eq_mul_div,mul_div_assoc,s,remR,Ordered.Sections.R]
    ring
  have i0 := zero_le_one.trans c.infl1
  have R0 := c.d.p.band.R0.le
  rw [eq]
  exact ⟨mul_le_mul (mul_le_mul c.d.p.band.upper c.infl i0 c.d.p.band.U0.le) c.hi c.v0.le
    (mul_nonneg c.d.p.band.U0.le c.f0.le),mul_nonneg (mul_nonneg R0 i0) c.v0.le⟩

theorem moment_le : odds m r*momentCharge p k m r G H w.c w.s w.ta ≤
    xParam m*(g.U*(w.T*(w.om*(w.s/2+1/96*z.y*w.Vy)+(w.ta/2+3*(1/96*g.U*w.c)*(g.U*z.f*w.M)+
      1/96*z.y*w.Vy*(w.km+2*(1/96*g.U*w.c)))))) := by
  obtain ⟨o1,o0⟩ := c.odds_share
  obtain ⟨m1,m0⟩ := c.middle
  have t0 := (p.Tpos k (le_refl (0:ℝ))).le
  have sl0 : 0 ≤ share m r*lowEnergy m r G H := mul_nonneg c.share_low.le c.low0
  have sl := mul_le_mul c.share_high (c.low1 e) c.low0 (c.share_low.le.trans c.share_high)
  have w0 : 0 ≤ width p := add_nonneg p.dp.le (le_max_right _ _)
  have d0 := c.drift0
  have d1 := c.drift_high
  have ka := c.kap_abs e
  have a0 := abs_nonneg p.κ
  have s0 := c.s.s
  have ta0 := c.s.ta
  have q1 := mul_le_mul (c.wide e) (add_le_add_right sl (w.s/2)) (by positivity) c.s.om
  have q2 := mul_le_mul (mul_le_mul_of_nonneg_left d1 (by norm_num : (0:ℝ) ≤ 3)) m1 m0
    (by linarith only [d0,d1])
  have q3 := mul_le_mul sl (add_le_add ka (mul_le_mul_of_nonneg_left d1 (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity) (sl0.trans sl)
  have q := add_le_add q1 (add_le_add (add_le_add_right q2 (w.ta/2)) q3)
  have q0 : 0 ≤ width p*(w.s/2+share m r*lowEnergy m r G H)+
      (w.ta/2+3*drift m r w.c*(((r-1:ℕ):ℝ)/n*sums m r 2 G H)+
        share m r*lowEnergy m r G H*(|p.κ|+2*drift m r w.c)) := by positivity
  have t := mul_le_mul (c.tk e v) q q0 c.s.T
  unfold momentCharge
  exact (le_of_eq (mul_assoc _ _ _).symm).trans ((mul_le_mul o1 t (mul_nonneg t0 q0)
    (mul_nonneg c.x0.le c.d.p.band.U0.le)).trans_eq (mul_assoc _ _ _))

theorem linear_le : linearCharge p k m r n w.a w.b ≤
    xParam m*(g.U*w.be*(1/(1-1/96))*(w.a/2+z.ρ*w.b)) := by
  have x0 := c.x0.le
  have b0 := (p.beta_pos k (le_refl (0:ℝ))).le
  have l0 := c.d.p.band.l0.le
  have f := c.d.q.f
  have r0 := (rate_pos (by have := f.hr; omega) f.within).le
  have d0 := zero_le_one.trans (diff_one (by have := c.d.q.hm; omega : 2 ≤ m) f.hr)
  have a := mul_le_mul (mul_le_mul c.d.p.band.high_l (c.beta e v) b0 c.d.p.band.U0.le)
    c.d.p.band.residual d0 (mul_nonneg c.d.p.band.U0.le c.s.be)
  have bb := add_le_add_right (mul_le_mul_of_nonneg_right (c.d.p.rho f) c.s.b) (w.a/2)
  have t := mul_le_mul a bb (add_nonneg (by linarith only [c.s.a]) (mul_nonneg r0 c.s.b))
    ((mul_nonneg (mul_nonneg l0 b0) d0).trans a)
  have u := mul_le_mul_of_nonneg_left t x0
  unfold linearCharge
  linarith only [u]

theorem square_le : squareCharge p k m r G H w.c ≤ xParam m*(2*g.U*(1/96)*w.D*w.K) := by
  have x0 := c.x0.le
  have l0 := c.d.p.band.l0.le
  have k0 : 0 ≤ expense p k m r (w.c+drift m r w.c) := p.K_pos k (add_nonneg c.c0 c.drift0)
  have a := mul_le_mul c.d.p.band.high_l c.x1 x0 c.d.p.band.U0.le
  have bb := mul_le_mul a c.D c.D0 ((mul_nonneg l0 x0).trans a)
  have t := mul_le_mul bb (c.expense_le e v) k0
    ((mul_nonneg (mul_nonneg l0 x0) c.D0).trans bb)
  have u := mul_le_mul_of_nonneg_left t x0
  unfold squareCharge
  linarith only [u]

end Cell

#print axioms Cell.expense_le
#print axioms Cell.moment_le
#print axioms Cell.linear_le
#print axioms Cell.square_le
end Erdos1020.Slice.Traces.Peak.Nodes
