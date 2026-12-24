import Erdos1020General.OuterScalar

/-! Supply the ramp angle independently in each rectangle. Either the site cap or the cap on the variance ratio may be used. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace EndTest
variable {q : Quota ℝ} {w : Values} {P g : ℝ}

def Angle (q : Quota ℝ) (P g a : ℝ) : Prop :=
  (q.d0 ≤ K q P ∧ q.d0*(K q P-q.d0) ≤ P*(a-g)*q.nu) ∨
  (K q P ≤ q.d0 ∧ (a*(K q P-q.d0) ≤ P*(a-g)*q.Z ∨
    (0 < q.cap ∧ K q P-q.d0 ≤ P*(a-g)*q.cap)))

theorem angle_le (d : Proper q) (e : Base q P g) (h : Possible q P g w)
    {a : ℝ} (p : 0 < a) (l : Angle q P g a) : w.z ≤ a*w.T := by
  by_contra! j
  have t : P*(a-g)*w.T < K q P-w.d := by
    linarith only [mul_lt_mul_of_pos_left j e.pos,substitution e h]
  rcases l with ⟨k,s⟩|⟨k,s⟩
  · have x : 0 ≤ P*(a-g) := nonneg_of_mul_nonneg_left
      ((mul_nonneg (d.eps.trans d.ge.le) (sub_nonneg.mpr k)).trans s) d.nu
    have y : w.d*(K q P-w.d) ≤ q.d0*(K q P-q.d0) := by
      have u : 0 ≤ w.d+q.d0-K q P := by linarith only [e.limit,h.d]
      linarith only [mul_nonneg (sub_nonneg.mpr h.d) u]
    linarith only [y,s,mul_lt_mul_of_pos_left t (d_pos d h),mul_le_mul_of_nonneg_left h.height x]
  have z : P*(a-g)*w.T < K q P-q.d0 := t.trans_le (sub_le_sub_left h.d _)
  have f : P*(a-g) ≤ 0 := nonpos_of_mul_nonpos_left
    (z.le.trans (sub_nonpos.mpr k)) h.T
  rcases s with u|⟨u,v⟩
  · linarith only [mul_lt_mul_of_pos_left z p,u,
      mul_le_mul_of_nonpos_left (j.trans_le h.site).le f]
  have w1 := h.cap.resolve_left u.ne'
  exact (not_le.mpr z) (v.trans (mul_le_mul_of_nonpos_left w1 f))

def Slope (q : Quota ℝ) (P g a k : ℝ) :=
  k ≤ 0 ∨ (0 < a ∧ k*q.b ≤ a*((1-g)-q.f*(q.mass+a)) ∧ Angle q P g a)

theorem slope_le (d : Proper q) (e : Base q P g) (h : Possible q P g w)
    {a k : ℝ} (p : Slope q P g a k) : q.d0+k*w.T ≤ w.d := by
  rcases p with z|⟨u,v,i⟩
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg z h.T.le)).trans h.d
  have t : k ≤ q.slope g a := (le_div_iff₀ d.b).mpr v
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right t h.T.le))
    (h.ramp a u (angle_le d e h u i))

end EndTest

#print axioms EndTest.angle_le
#print axioms EndTest.slope_le
end Erdos1020.Slice.Traces.Outer
