import Erdos1020General.OppositeMean

/-! Spectral estimates when the two remaining rows have sizes r and r-1.
The degree-two disjoint eigenvalue here is rho/2. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H f : Row n → ℝ}

theorem three_rates (hr : 3 ≤ r) (pop : n = 3*r-1) :
    lo r (n-r) ≤ 1/2 ∧ hi r (n-r) ≤ 1/4 ∧ rate n r ≤ 3/5 := by
  have a : lo r (n-r) ≤ 1/2 := by
    simpa [xParam] using lo_bound (k := 2) le_rfl hr pop
  refine ⟨a,?_,?_⟩
  · have b : ((r-2:ℕ):ℝ)/(n-r-2:ℕ) ≤ 1/2 := by
      have u : (0:ℝ) < (n-r-2:ℕ) := by exact_mod_cast (show 0 < n-r-2 by omega)
      rw [div_le_div_iff₀ u (by norm_num)]
      exact_mod_cast (show (r-2)*2 ≤ 1*(n-r-2) by omega)
    rw [hi]
    linarith only [mul_le_mul a b (by positivity) (by norm_num)]
  · have u : (0:ℝ) < (n-r:ℕ) := by exact_mod_cast (show 0 < n-r by omega)
    rw [rate,div_le_div_iff₀ u (by norm_num)]
    exact_mod_cast (show r*5 ≤ 3*(n-r) by omega)

theorem higher (p : Probability r f) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    ip r (D r f) f ≤ cov r f f ∧
    ip r (D r f) f ≤ linearGram r f f + cov r f f / 4 ∧
    ip r (D r f) (D r f) ≤ linearGram r f f + 1/16 := by
  obtain ⟨l,h,_⟩ := three_rates hr pop
  obtain ⟨pn,le⟩ := linear_size (by omega : 1 ≤ r) (by omega) f
  have b := projected_fin hr (by omega : 2*r ≤ n) f
  have c := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr le)
  have sq : lo r (n-r)^2 ≤ 1/4 := by nlinarith only [lo_nonneg r (n-r),l]
  have z := b.square_bound (hi_le_lo hr (show r ≤ n-r by omega))
  refine ⟨?_,?_,?_⟩
  · linarith only [b.2.1,c,le]
  · linarith only [b.2.1,c,pn]
  linarith only [z,mul_le_mul_of_nonneg_right sq (sub_nonneg.mpr le),pn,p.quarter]

theorem disjoint_square (hr : 2 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) :
    ip r (K r univ f) (K r univ f) =
      mean r f^2 + rate n r^2 * ip r (D r f) (D r f) := by
  have h : mean r (K r univ f) = mean r f :=
    avg_disj_marginal _ _ _ (by rw [card_univ,Fintype.card_fin]; omega) _
  have g : mean r (fun _ : Row n => mean r f^2) = mean r f^2 :=
    avg_const (powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)) _
  have h1 := rate_pos hr (by omega : r < n)
  have e : rate n r ^ 2 * ip r (D r f) (D r f) =
      mean r (fun _ : Row n => mean r f^2) - 2*mean r f*mean r (K r univ f) +
      ip r (K r univ f) (K r univ f) := by
    unfold ip dot
    change _ = avg _ _ - _ * avg _ _ + _
    rw [← avg_mul_left,← avg_mul_left _ (2*_),← avg_sub,← avg_add]
    refine avg_congr fun X _ => ?_
    have a : D r f X = (mean r f - K r univ f X) / rate n r := by
      rw [D,Fintype.card_fin,ratio_one]; rfl
    rw [a]
    field_simp
    ring
  rw [h,g] at e
  linarith only [e]

theorem joint_lower (p : Pair 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    let m := mean r T
    let b := lowWeight 3 r
    let u := b^2 * energy 2 r G H + 1/16
    m^3 ≤ excess r G H/4 + ((1+2*m)*rate n r + rate n r^2)*u := by
  have t : 2 ≤ r := by omega
  have hn : r < n := by omega
  have z := rate_pos t hn
  have u := p.blend_prob t 2 le_rfl
  have a : 0 ≤ mean r (upperTest 2 r G H) := (avg_range u).1
  obtain ⟨_,q,s⟩ := higher u hr pop
  rw [scaled_energy (k := 2) le_rfl t hn] at q s
  have l := mul_le_mul_of_nonneg_left (q.trans (add_le_add_right
    (div_le_div_of_nonneg_right u.quarter (show (0:ℝ) ≤ 4 by norm_num)) _)) z.le
  rw [D_pair t hn] at l
  have b := observation p t pop
  dsimp only at b ⊢
  rw [disjoint_square t (by omega)] at b
  linarith only [b,mul_le_mul_of_nonneg_left s (sq_nonneg (rate n r)),
    mul_le_mul_of_nonneg_left l (show 0 ≤ 1+2*mean r (upperTest 2 r G H) by positivity)]

#print axioms three_rates
#print axioms joint_lower
end Erdos1020.Slice.Ordered
