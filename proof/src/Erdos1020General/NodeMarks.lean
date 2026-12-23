import Erdos1020General.NodeClose

/-! The marked mean falls below the point ceiling, and gives the cubic condition for a smaller cap. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
open Low.Test Peak.Test
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {i : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ}

theorem inflation_top (f : Frame m r M T) : inflation n r ≤ 1+xParam m := by
  have hr := f.hr
  have hm := f.hm
  have a : (r:ℝ) < n := by exact_mod_cast f.within
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have c : (n:ℝ) = m*r+r-1 := by
    have e := f.ext_eq
    unfold extensions at e
    linarith only [e]
  rw [inflation,xParam,div_le_iff₀ (sub_pos.mpr a),c]
  have m0 : (m:ℝ) ≠ 0 := by linarith only [m1]
  have : (1+1/(m:ℝ))*(m*r+r-1-r) = m*r+r-1-1/m := by field_simp; ring
  rw [this]
  linarith only [div_le_one_of_le₀ m1 (zero_le_one.trans m1)]

theorem mark_bound (d : Block i m r g z b M T G H) (h : 0 ≤ b.S-g.f*(13/50)) :
    markMean m r M G H ≤ z.f*(b.S-g.f*(13/50)) := by
  have f := d.q.f
  have hr := f.hr
  have hn := f.within
  have hm := d.q.hm
  have s := d.p.band.s
  have xx := pow_le_pow_left₀ d.p.band.x.le d.p.band.xmax 2
  have e := (mul_le_mul_of_nonneg_left d.q.marks.le s.fp).trans (mark_loss f d.q.o
    ((s.fx.trans (sub_le_sub_left xx 1)).trans (debit_top (by omega) hr))
    ((s.fd.trans d.p.band.d).trans (debit_low (by omega) hr)))
  have i0 := inflation_pos (by omega) hn
  have t := mul_le_mul_of_nonneg_left e i0.le
  have a : inflation n r*markScale n m r = mean r (number M) := by
    rw [markScale,← mul_assoc,inflate_kap (by omega) hn,number_mean hn.le,f.size]
    ring
  rw [← mul_assoc (inflation n r) (markScale n m r),a] at t
  have l : 0 ≤ pointCap m r G H-markMean m r M G H := by
    apply nonneg_of_mul_nonneg_right ((mul_nonneg s.fp (by norm_num : (0:ℝ) ≤ 13/50)).trans e)
    exact mul_pos f.kap_pos (by have := f.hm; positivity)
  have u := t.trans (mul_le_of_le_one_left l f.expected_marks)
  have p : pointCap m r G H = inflation n r*Peak.ceiling m r G H := by
    rw [← ceiling_eq f d.q.o,mul_div_cancel₀ _ i0.ne']
  have w := mul_le_mul_of_nonneg_left d.limit i0.le
  rw [p] at u
  apply le_trans _ (mul_le_mul_of_nonneg_right (d.p.infl f) h)
  linarith only [u,w]

/-! Translate the two conditions on the marked labels to a condition on the variance. -/
structure Marked (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (V s q t K : ℝ) : Prop where
  t0 : 0 ≤ t
  K1 : 1 ≤ K
  gap : 0 ≤ b.S-g.f*(13/50)
  q : z.f*(b.S-g.f*(13/50)) ≤ q
  first : t^2 ≤ (K-1)*(z.Y*V)
  second : s^2+2*s*t ≤ (K+z.Y/(g.U*(1+1/96)))*(g.R*V)

theorem Marked.apply {V s q t K : ℝ} (c : Marked g z b V s q t K)
    (d : Block i m r g z b M T G H) (V0 : 0 ≤ V) (lo : V ≤ energy m r G H) (s0 : 0 ≤ s)
    (cap : ∀ a, shift m r G H a ≤ s) :
    sums m r 3 G H ≤ (q*K-2*t)*sums m r 2 G H := by
  have f := d.q.f
  have hr := f.hr
  have hn := f.within
  have i1 := (normF_infl f).2
  have i0 : 0 < inflation n r := one_pos.trans_le i1
  have iu := inflation_top f
  have x0 := d.p.band.x
  have x1 := d.p.band.xmax
  have R0 := d.p.band.R0
  have y0 : 0 < 1/(r:ℝ) := by have : 0 < r := by omega
                              positivity
  have K0 : 0 ≤ K := zero_le_one.trans c.K1
  have big : V ≤ inflation n r*energy m r G H :=
    lo.trans (le_mul_of_one_le_left d.v.le i1)
  have W : z.Y*V ≤ spreadSq n m r G H := by
    rw [spread_eq f,mul_assoc]
    exact mul_le_mul d.p.ymin big V0 y0.le
  refine marked_cap f d.q.o (S := inflation n r*s) (fun a => ?_) c.t0
    ((mark_bound d c.gap).trans c.q) K0 ?_ ?_
  · have t := mul_le_mul_of_nonneg_left (cap a) i0.le
    apply le_trans (le_of_eq _) t
    unfold shift
    field_simp
  · have := mul_le_mul_of_nonneg_left W (sub_nonneg.mpr c.K1)
    linarith only [this,c.first]
  · have rr : Traces.ratio m r = 1/(r:ℝ)/((1+xParam m)*remR r) := by
      rw [Traces.ratio,remR,R_eq hr]
    have low : z.Y/(g.U*(1+1/96)) ≤ Traces.ratio m r := by
      rw [rr]
      exact div_le_div₀ y0.le d.p.ymin (mul_pos (by linarith only [x0]) R0)
        ((mul_le_mul (add_le_add_right x1 1) d.p.band.upper R0.le (by norm_num)).trans_eq
          (mul_comm _ _))
    have ra := f.ratio_bounds.1
    have l0 : 0 ≤ s^2+2*s*t := by have := c.t0; positivity
    have h1 : s^2+2*s*t ≤ (K+Traces.ratio m r)*(remR r*(energy m r G H)) := by
      apply c.second.trans
      apply (mul_le_mul_of_nonneg_right (add_le_add_right low K)
        (mul_nonneg d.p.band.e.rp.le V0)).trans
      apply mul_le_mul_of_nonneg_left _ (add_nonneg K0 ra.le)
      exact mul_le_mul d.p.band.lower lo V0 R0.le
    have h2 : (inflation n r*s)^2+2*(inflation n r*s)*t ≤
        inflation n r*((1+xParam m)*(s^2+2*s*t)) := by
      have a := mul_le_mul_of_nonneg_right iu (sq_nonneg s)
      have e := mul_nonneg x0.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s0) c.t0)
      have := mul_le_mul_of_nonneg_left (show inflation n r*s^2+2*s*t ≤
        (1+xParam m)*(s^2+2*s*t) by linarith only [a,e]) i0.le
      linarith only [this]
    have xp : 0 < 1+xParam m := by linarith only [x0]
    calc Traces.ratio m r*((inflation n r*s)^2+2*(inflation n r*s)*t)
        ≤ Traces.ratio m r*(inflation n r*((1+xParam m)*((K+Traces.ratio m r)*
            (remR r*(energy m r G H))))) := mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 xp.le) i0.le)) ra.le
      _ = (K+Traces.ratio m r)*spreadSq n m r G H := by
          rw [spread_eq f]
          nth_rw 1 [rr]
          have := R0.ne'
          have := xp.ne'
          field_simp

#print axioms inflation_top
#print axioms mark_bound
#print axioms Marked.apply
end Erdos1020.Slice.Traces.Peak.Nodes
