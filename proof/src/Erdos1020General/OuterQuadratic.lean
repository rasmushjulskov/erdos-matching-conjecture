import Erdos1020General.OuterAngles

/-! A reciprocal-square tangent verifies the final sign without square roots. The second branch allows a negative slope on a bounded interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace EndTest
variable {q : Quota ℝ} {w : Values} {P g : ℝ}

structure Choice (α : Type) where
  angle : α
  k : α
  u : α
  t : α

structure Coeff (α : Type) where
  M : α
  H : α
  N : α

def coeffs (q : Quota ℝ) (P g : ℝ) (t : Choice ℝ) : Coeff ℝ :=
  ⟨P*(1-g)*((1-g)*(1+q.extra)-q.f*g)+(S q P g-t.u)*t.k,
    (S q P g-t.u)*q.d0+q.beta*t.k-q.f*(1-g)*K q P-P*(q.beta*g+q.err),
    q.beta*(q.d0-q.eps)+t.u*q.nu⟩

def Up (c : Coeff ℝ) (t B : ℝ) :=
  0 ≤ c.N ∧ 0 < c.H+2*t*c.N ∧
    (0 ≤ c.M-t^2*c.N ∨ (0 < B ∧ 0 < c.H+2*t*c.N+(c.M-t^2*c.N)*B))

theorem tangent {c : Coeff ℝ} {t B T : ℝ} (p : Up c t B) (v : 0 < T)
    (u : B = 0 ∨ T ≤ B) : 0 < c.M*T+c.H+c.N/T := by
  obtain ⟨n,h,q⟩ := p
  have e : 0 < c.H+2*t*c.N+(c.M-t^2*c.N)*T := by
    rcases q with w|⟨w,z⟩
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg w v.le)
    rcases le_total 0 (c.M-t^2*c.N) with l|l
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg l v.le)
    exact lt_of_lt_of_le z (add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (u.resolve_left w.ne') l))
  apply pos_of_mul_pos_left _ v.le
  rw [add_mul,div_mul_cancel₀ _ v.ne']
  linarith only [mul_pos e v,mul_nonneg n (sq_nonneg (1-t*T))]

structure Verdict (q : Quota ℝ) (P g : ℝ) (t : Choice ℝ) : Prop where
  base : Base q P g
  slope : Slope q P g t.angle t.k
  u : 0 ≤ t.u
  top : t.u ≤ S q P g
  test : Up (coeffs q P g t) t.t q.cap

theorem reject (d : Proper q) {t : Choice ℝ} (v : Verdict q P g t) (h : Possible q P g w) :
    False := by
  have l := slope_le d v.base h v.slope
  have y := necessary d v.base h
  have p := tangent v.test h.T h.cap
  let c := coeffs q P g t
  have a : 0 < (c.M*w.T+c.H)*w.T+c.N := by
    have e := mul_pos p h.T
    rw [add_mul,div_mul_cancel₀ _ h.T.ne'] at e
    exact e
  have b := mul_le_mul_of_nonneg_right y h.T.le
  rw [add_mul,div_mul_cancel₀ _ h.T.ne'] at b
  have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (sub_nonneg.mpr v.top)) h.T.le
  dsimp only [c,coeffs] at a
  linarith only [a,b,f,mul_le_mul_of_nonneg_left h.height v.u,mul_le_mul_of_nonneg_left l d.beta]

end EndTest

#print axioms EndTest.tangent
#print axioms EndTest.reject
end Erdos1020.Slice.Traces.Outer
