module
public import Mathlib.Tactic

/-! The denominator of the negative contribution in the mixed comparison. -/

@[expose] public section
noncomputable section
namespace Erdos1020.Slice.LinkPrice

def lowerRate (X Y R₀ R₁ : ℝ) :=
  R₀*(1-X)/(2+X*max 0 (R₁-4*Y))

def upperRate (X y₁ R₁ : ℝ) := R₁/(2*(1-2*X*y₁))

def mixedRate (x y R : ℝ) := R*(1-x)/(2+x*(R*(1-x)-4*y))

variable {x X y Y y₁ R R₀ R₁ : ℝ}

theorem mixed_eq (hx : 0 < x) (h2 : 0 < 1-2*x*y)
    (hu : x ≤ 1) (hr : 0 ≤ R) :
    let c := x*R/(1-2*x*y)
    let c₁ := c*(1-x)/2
    c₁/(x*(1+c₁)) = mixedRate x y R := by
  have v := sub_nonneg.mpr hu
  have d : 0 < 2+x*(R*(1-x)-4*y) := by
    linarith only [h2,mul_nonneg hx.le (mul_nonneg hr v)]
  dsimp only [mixedRate]
  rw [div_eq_div_iff (by positivity) d.ne']
  generalize eq : 1-2*x*y = d₂ at h2 ⊢
  field_simp
  rw [← eq]
  ring

theorem signed_rates (hx : 0 ≤ x) (hX : x ≤ X) (hu : X ≤ 1)
    (hy : 0 ≤ y) (yl : Y ≤ y) (yh : y ≤ y₁) (hr : 0 ≤ R₀)
    (rl : R₀ ≤ R) (rh : R ≤ R₁) (h2 : 0 < 1-2*X*y₁) :
    0 ≤ lowerRate X Y R₀ R₁ ∧ lowerRate X Y R₀ R₁ ≤ mixedRate x y R ∧
      mixedRate x y R ≤ upperRate X y₁ R₁ := by
  have xn := hx.trans hX
  have v := sub_nonneg.mpr hu
  have rn := hr.trans rl
  have lo := mul_le_mul rl (sub_le_sub_left hX 1) v rn
  have pos := mul_nonneg hr v
  have hi := (mul_le_of_le_one_right rn (sub_le_self 1 hx)).trans rh
  have xy := mul_le_mul hX yh hy xn
  have lp : 0 < 2*(1-2*X*y₁) := by positivity
  have dl : 2*(1-2*X*y₁) ≤ 2+x*(R*(1-x)-4*y) := by
    linarith only [xy,mul_nonneg hx (pos.trans lo)]
  have du : 2+x*(R*(1-x)-4*y) ≤ 2+X*max 0 (R₁-4*Y) := by
    apply add_le_add le_rfl
    apply le_trans (mul_le_mul_of_nonneg_left _ hx)
    · exact mul_le_mul_of_nonneg_right hX (le_max_left _ _)
    · exact le_max_of_le_right (by linarith only [hi,yl])
  have dp := lp.trans_le dl
  exact ⟨div_nonneg pos (dp.le.trans du), div_le_div₀ (pos.trans lo) lo dp du,
    div_le_div₀ ((pos.trans lo).trans hi) hi lp dl⟩

theorem signed_allowance {l u r N t : ℝ} (pos : 0 ≤ l) (lo : l ≤ r)
    (hi : r ≤ u) (ht : t ≤ N) : r*t ≤ max (l*N) (u*N) := by
  apply le_trans (mul_le_mul_of_nonneg_left ht (pos.trans lo))
  rcases le_total N 0 with n|n
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right lo n)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_right hi n)

theorem rank_seven :
    mixedRate (1/96) (1/7) (6/7) < (6/7)*(1-1/96)/2 ∧
    lowerRate (1/96) (1/7) (6/7) (6/7) < mixedRate (1/96) (1/7) (6/7) := by
  norm_num [mixedRate,lowerRate,max_def]

#print axioms mixed_eq
#print axioms signed_rates
#print axioms signed_allowance
#print axioms rank_seven
end Erdos1020.Slice.LinkPrice
