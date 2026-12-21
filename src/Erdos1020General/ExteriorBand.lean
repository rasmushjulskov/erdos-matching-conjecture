import Erdos1020General.ExteriorPay

/-! Spectral cost of the exterior terms above degree one. The negative
odd eigenvalues are kept, with total allowance 1/196 after scaling. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a c u : ℝ}

theorem rates (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n) :
    5*r ≤ n ∧ rate n r ≤ 3/29 ∧ lo r (n-r) ≤ 1/14 ∧ hi r (n-r) ≤ 1/196 := by
  have b : lo r (n-r) ≤ 1/14 := by
    have d : 0 < n-r-1 := by omega
    rw [lo,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (r-1)*14 ≤ 1*(n-r-1) by omega)
  refine ⟨by omega,?_,b,?_⟩
  · have d : 0 < n-r := by omega
    rw [rate,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show r*29 ≤ 3*(n-r) by omega)
  have e : ((r-2:ℕ):ℝ)/(n-r-2:ℕ) ≤ 1/14 := by
    have d : 0 < n-r-2 := by omega
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (r-2)*14 ≤ 1*(n-r-2) by omega)
  exact (mul_le_mul b e (by positivity) (by norm_num)).trans (by norm_num)

theorem Costs.second (h : Costs r W Z) : cov r Z Z ≤ 9/4 * mean r W := by
  have t : ip r Z Z ≤ 21/10 * mean r Z := by
    rw [mean,← avg_mul_left]
    exact avg_mono fun X hx => mul_le_mul_of_nonneg_right (h.marked X hx).2 (h.marked X hx).1
  unfold cov
  linarith only [t,h.loss,sq_nonneg (mean r Z),h.range.mean_range.1]

theorem Costs.residual (h : Costs r W Z) (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n) :
    ip r (D r W) W ≤ linearGram r W W + 1/196 * mean r W ∧
    linearGram r W Z - 3/28 * mean r W ≤ ip r (D r W) Z := by
  obtain ⟨size,_,l,rh⟩ := rates hr hn
  have room : 2*r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have p := projected_fin hr (by omega) W
  have v := h.range.mean_range.1
  obtain ⟨p0,p1⟩ := linear_size (by omega : 1 ≤ r) (by omega : r < n) W
  have g : cov r W W - linearGram r W W ≤ mean r W := by
    linarith only [h.range.variance_bound,p0,sq_nonneg (mean r W)]
  constructor
  · have ub := mul_le_mul rh g (sub_nonneg.mpr p1) (by norm_num)
    linarith only [ub,p.2.1]
  have z : ip r (rest r Z) (rest r Z) ≤ 9/4 * mean r W := by
    rw [rest_pair (by omega) (by omega)]
    exact (sub_le_self _ (linear_size (by omega) (by omega) Z).1).trans h.second
  have d : ip r (Drest r W) (Drest r W) ≤ 1/196 * mean r W := by
    rw [second_pair (by omega) room]
    refine (p.square_bound (hi_le_lo hr (by omega))).trans ?_
    have ls : lo r (n-r)^2 ≤ 1/196 :=
      (pow_le_pow_left₀ (lo_nonneg _ _) l 2).trans (by norm_num)
    exact mul_le_mul ls g (sub_nonneg.mpr p1) (by norm_num)
  have q := (ip_cauchy r (Drest r W) (rest r Z)).trans
    (mul_le_mul d z (nonneg _ _) (by positivity))
  rw [first_pair (by omega) room] at q
  have t : linearGram r W Z - ip r (D r W) Z ≤ 3/28 * mean r W :=
    le_of_sq_le_sq (by linarith only [q]) (by positivity)
  linarith only [t]

theorem Costs.band (h : Costs r W Z) (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n)
    (cl : 0 ≤ c) (cu : c ≤ 1) (pos : 0 < mean r W)
    (linBound : linearGram r W W - linearGram r W Z ≤ u*mean r W)
    (off : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X) :
    a+c*mean r W-mean r Z ≤ rate n r * (u+11/98) := by
  have test : a * mean r W + c*ip r (K r univ W) W ≤ ip r (K r univ Z) W := by
    simp only [mean,ip,dot,← avg_mul_left,← avg_add]
    refine avg_mono fun X hx => ?_
    rcases (h.range X hx).1.eq_or_lt with hz | hp
    · simp [← hz]
    linarith only [mul_le_mul_of_nonneg_right (off X hx hp) hp.le]
  have sw : ip r (K r univ Z) W = ip r (K r univ W) Z := by
    exact dotK univ r r Z W
  rw [sw] at test
  have p := D_pair (by omega : 2 ≤ r) (by omega : r < n) W Z
  obtain ⟨l,m⟩ := h.residual hr hn
  have top : c*ip r (D r W) W ≤ linearGram r W W + 1/196 * mean r W :=
    (mul_le_mul_of_nonneg_left l cl).trans
      (mul_le_of_le_one_left (add_nonneg (nonneg _ _) (by positivity)) cu)
  have hp := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  apply le_of_mul_le_mul_right _ pos
  linarith only [test,p,mul_le_mul_of_nonneg_left top hp.le,
    mul_le_mul_of_nonneg_left m hp.le,mul_le_mul_of_nonneg_left linBound hp.le,
    congrArg (c * ·) (D_pair (by omega : 2 ≤ r) (by omega : r < n) W W)]

#print axioms rates
#print axioms Costs.residual
#print axioms Costs.band
end Erdos1020.Slice.Exterior
