import Erdos1020General.MarkPowers

/-! Cubic interpolation with a cut between the marks and the exterior
labels. The two versions use a root at zero or at the extremal lower
endpoint for the marks. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {c : Fin n → ℝ} {a z C d : ℝ}

theorem Frame.kap_pos (p : Frame m r M T) : 0 < EMC.kap n r :=
  have h := p.hr
  kap_pos_nat (by omega) (off_size p.hm (by omega) p.ground).2.1

theorem Frame.cubic_raw (p : Frame m r M T) (hc : ∑ i, c i = 0)
    (sep : Separates M T c z) (sq : ∀ i ∈ M, (c i-d)^2 ≤ (C-d)^2) :
    powMass (kap n r) univ c 3 ≤ 2*d*variance r c+(C-d)^2*markScale n m r*avg M c+
      z*(variance r c-(markScale n m r*(C-d)^2-kap n r*n*d^2)) := by
  let g i := (c i-z)*(c i-d)^2
  have x : ∑ i ∈ M, g i ≤ (C-d)^2*((m:ℝ)*avg M c-m*z) := by
    rw [← p.size,← K5M2.sum_eq_card_mul_avg,← nsmul_eq_mul,← sum_const,
      ← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm ((C-d)^2)]
    exact mul_le_mul_of_nonneg_left (sq i hi) (sub_nonneg.mpr (sep.1 _ hi))
  have y : ∑ i ∈ T, g i ≤ 0 := sum_nonpos fun i hi =>
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sep.2 _ hi)) (sq_nonneg _)
  have f : ∑ i, g i ≤ (C-d)^2*((m:ℝ)*avg M c-m*z) := by
    rw [← p.all,sum_union p.order.disjoint]
    exact (add_le_of_nonpos_right y).trans x
  have v (i) : g i = c i^3-(2*d+z)*c i^2+(d^2+2*z*d)*c i-z*d^2 := by unfold g; ring
  simp only [v,sum_sub_distrib,sum_add_distrib,← mul_sum,hc,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin] at f
  unfold powMass markScale variance
  linarith only [mul_le_mul_of_nonneg_left f p.kap_pos.le]

theorem Frame.ratio_area (p : Frame m r M T) (C : ℝ) :
    markScale n m r*(C-(-ratio m r*C))^2 - kap n r*n*(-ratio m r*C)^2 =
      markScale n m r*(1+ratio m r)*C^2 := by
  have h := card_pos.mpr p.nonempty.2
  have e : (n:ℝ) = (m:ℝ)+T.card := by
    exact_mod_cast (show n = m+T.card by rw [← p.size,p.total,p.ground])
  rw [markScale,p.ratio_eq]
  have z : ((m:ℝ)+T.card)*((m:ℝ)/T.card)^2 = (m:ℝ)*(m/T.card)*(1+(m:ℝ)/T.card) := by
    field_simp
    ring
  have u := congrArg (· * (((m:ℝ)/T.card)^2)) e
  linarith only [congrArg (· * (kap n r*C^2)) (u.trans z)]

theorem Frame.cubic (p : Frame m r M T) (hc : ∑ i, c i = 0)
    (sep : Separates M T c z) (cap : ∀ i ∈ M, c i ≤ C) :
    powMass (kap n r) univ c 3 ≤ 2*(-ratio m r*C)*variance r c+
      (C-(-ratio m r*C))^2*markScale n m r*avg M c+
      z*(variance r c-markScale n m r*(1+ratio m r)*C^2) := by
  obtain ⟨_,lo,lt,_,_⟩ := p.cut_bounds hc sep cap
  rw [← p.ratio_area C]
  exact p.cubic_raw hc sep fun i hi =>
    pow_le_pow_left₀ (sub_nonneg.mpr (lo.trans (lt.trans (sep.1 i hi))))
      (sub_le_sub (cap i hi) le_rfl) 2

theorem Frame.cubic_zero (p : Frame m r M T) (hc : ∑ i, c i = 0)
    (sep : Separates M T c z) (cap : ∀ i ∈ M, c i ≤ C) :
    powMass (kap n r) univ c 3 ≤ C^2*markScale n m r*avg M c+
      z*(variance r c-markScale n m r*C^2) := by
  obtain ⟨q,lo,lt,_,u⟩ := p.cut_bounds hc sep cap
  have sq (i) (hi : i ∈ M) : (c i-0)^2 ≤ (C-0)^2 := by
    rw [sub_zero,sub_zero,sq_le_sq]
    have h : -C ≤ -ratio m r*C := by
      linarith only [mul_le_mul_of_nonneg_right p.ratio_bounds.2 (q.trans u)]
    exact (abs_le.mpr ⟨h.trans (lo.trans (lt.trans (sep.1 i hi))),cap i hi⟩).trans (le_abs_self _)
  simpa using p.cubic_raw hc sep sq

#print axioms Frame.cubic_raw
#print axioms Frame.cubic
#print axioms Frame.cubic_zero
end Erdos1020.Slice.Traces
