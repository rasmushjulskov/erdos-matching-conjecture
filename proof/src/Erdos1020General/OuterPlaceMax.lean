import Erdos1020General.OuterPricesMax

/-! Control the largest label by charging the common and excess parts of the two singleton probabilities separately. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Span
variable {i : ℕ} {d : Rank ℝ} (z : Span i m r d)
include z

theorem common : feeTop m r/failure (m+1) (r-1) ≤ d.zf*(feeTop m r+d.T₁) := by
  have p := z.top_pos
  have q := z.p.T₁
  have a := z.p.D.trans_le z.failure_bound
  rw [← div_le_iff₀ (add_pos p q), show feeTop m r/failure (m+1) (r-1)/(feeTop m r+d.T₁) =
    feeTop m r/(failure (m+1) (r-1)*(feeTop m r+d.T₁)) by field_simp]
  refine le_trans ?_ z.c.z2
  rw [div_le_div_iff₀ (mul_pos a (add_pos p q)) (mul_pos z.p.D (add_pos z.p.A q))]
  have e := mul_le_mul_of_nonneg_right z.top_le q.le
  have f : feeTop m r*(d.A+d.T₁) ≤ d.A*(feeTop m r+d.T₁) := by linarith only [e]
  linarith only [mul_le_mul z.failure_bound f (mul_nonneg p.le (add_pos z.p.A q).le) a.le]

theorem excess : feeTop m r ≤ d.zf*d.T₁ :=
  z.top_le.trans ((div_le_iff₀ z.p.T₁).mp z.c.z1)

theorem site {v : Report} (h : Budget m r v) :
    v.site m r/R r ≤ (1+1/96)*d.zf*(v.s*v.w) := by
  have f := z.p.D.trans_le z.failure_bound
  have e := mul_le_mul_of_nonneg_right z.excess (sub_nonneg.mpr h.fees.2.1)
  have a := mul_le_mul_of_nonneg_right z.common h.fees.1
  have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z.t1
    (h.fees.1.trans h.fees.2.1)) z.p.zf.le
  have l : feeTop m r*(penalty (m+1) (r-1)*v.p+v.p') ≤ d.zf*(v.s*v.w) := by
    have q : penalty (m+1) (r-1) = 1/failure (m+1) (r-1)-1 := by
      rw [penalty,sub_div,div_self f.ne']
    rw [q,← h.eq]
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a,e,u]
  have w : 0 < v.w := lt_trans (by norm_num) h.window.1
  rw [Report.site,show (1+xParam m)*(1-lowerFail (m+1) r)*
      (penalty (m+1) (r-1)*v.p+v.p')/R r =
      (1+xParam m)*(feeTop m r*(penalty (m+1) (r-1)*v.p+v.p')) by rw [z.top_eq]; ring,
    mul_assoc (1+1/96)]
  exact (mul_le_mul_of_nonneg_left l (add_nonneg zero_le_one z.x.le)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl z.xmax)
      (mul_nonneg z.p.zf.le (mul_nonneg h.fees.2.2.1 w.le)))

theorem scale (h : Shape n m r) : inflation n r ≤ d.fr := by
  have hm := z.hm
  have hr := z.hr
  have u : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast (show r < n by have := h.room; omega))
  have a : inflation n r = 1+xParam m*(R r/omegaR m r) := by
    have g := h.tr
    have := h.room
    rw [ratio_one,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,
      Nat.cast_sub (by omega : r ≤ n)] at g
    rw [inflation,show xParam m*(R r/omegaR m r) = R r*(xParam m/omegaR m r) by ring,← g]
    field_simp
    ring
  rw [a]
  refine le_trans ?_ z.c.fr
  rw [mul_div_assoc]
  have l := one_div_le_one_div_of_le (div_pos z.e.om z.e.rp) z.omR
  rw [one_div_div,one_div_div] at l
  exact add_le_add le_rfl (mul_le_mul z.xmax l (div_nonneg z.R0.le z.o.le) (by norm_num))

theorem thin (h : Shape n m r) :
    inflation n (r-1) ≤ 1+1/96 ∧ Clip.ell n (r-1) ≤ 1+1/96 := by
  have hn := h.room
  have hr := z.hr
  have hm := z.hm
  have u := z.rp
  have e : 0 < (n:ℝ)-((r-1:ℕ):ℝ) :=
    sub_pos.mpr (by exact_mod_cast (show r-1 < n by omega))
  have t : (n:ℝ)/(n-((r-1:ℕ):ℝ)) = 1+xParam m := by
    have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [h.raw,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,xParam]
    rw [h.raw,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] at e
    field_simp
    ring_nf
    exact mul_inv_cancel₀ mp.ne'
  have l := t.le.trans (add_le_add (le_refl 1) z.xmax)
  constructor
  · exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) e.le).trans l
  apply le_trans _ l
  rw [Clip.ell,Clip.B,Nat.cast_sub (by omega : r-1-1 ≤ n)]
  exact fraction le_rfl (by positivity) e (sub_le_sub le_rfl
    (by exact_mod_cast (show r-1-1 ≤ r-1 by omega)))

end Span

end Test

#print axioms Test.Span.common
#print axioms Test.Span.site
#print axioms Test.Span.scale
#print axioms Test.Span.thin
end Erdos1020.Slice.Traces.Outer
