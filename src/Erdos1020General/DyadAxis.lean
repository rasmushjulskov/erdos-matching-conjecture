import Erdos1020General.DyadCoverage
import Erdos1020General.DyadCorner

/-! Every reciprocal argument in a closed interval has a normalized coordinate, including endpoints. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Slice.Parameters
noncomputable section

def Axis (p : Span) (n : ℕ) (x : ℝ) :=
  p.b ≠ 0 → p.d ≠ 0 →
    ((p.a:ℝ)*p.d+p.c*p.b)/(2*p.b*p.d) +
      ((p.c:ℝ)*p.b-p.a*p.d)/(2*p.b*p.d)*x = reciprocal n

theorem interpolate {a b y : ℝ} (l : a ≤ y) (r : y ≤ b) :
    ∃ t : ℝ, |t| ≤ 1 ∧ a+b+(b-a)*t = 2*y := by
  rcases l.eq_or_lt with e|e
  · exact ⟨-1,by norm_num,by linarith⟩
  have p := sub_pos.mpr (lt_of_lt_of_le e r)
  refine ⟨(2*y-a-b)/(b-a),?_,?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ p]; linarith
    rw [div_le_iff₀ p]; linarith
  rw [mul_div_cancel₀ _ p.ne']
  ring

theorem Span.normalized {s : Span} (h : s.holds n) (hn : 0 < n) :
    ∃ x : ℝ, |x| ≤ 1 ∧ Axis s n x := by
  have u : (s.a:ℝ)*n ≤ s.b := by exact_mod_cast h.1
  have v : (s.d:ℝ) ≤ s.c*n := by exact_mod_cast h.2
  have a : (s.a:ℝ)*s.d ≤ (s.b:ℝ)*s.d*reciprocal n := by
    rw [reciprocal,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right u (by positivity)
  have b : (s.b:ℝ)*s.d*reciprocal n ≤ (s.c:ℝ)*s.b := by
    rw [reciprocal,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    rw [mul_comm (s.b:ℝ),mul_right_comm (s.c:ℝ)]
    exact mul_le_mul_of_nonneg_right v (by positivity)
  obtain ⟨x,hx,w⟩ := interpolate a b
  refine ⟨x,hx,?_⟩
  intro hb hd
  rw [div_mul_eq_mul_div,← add_div,w]
  field_simp

theorem raw_axis {g : Grid} (t : Site g) (hi : degree g.step i ≤ g.order) :
    Contains t (Ball.raw i unit) (t.mon i) := by
  have h := Contains.raw t (unit:ℤ) hi
  rw [Int.cast_natCast,mul_div_cancel_left₀ _ unit_pos.ne'] at h
  exact h

theorem Axis.encloses {g : Grid} {p : Span} {t : Site g}
    (h : Axis p n x) (q : t.mon i = x) :
    Contains t (p.axis g i) (reciprocal n) := by
  unfold Span.axis
  split
  · exact Contains.reject _ _
  rename_i e
  push Not at e
  have h1 := Contains.fraction t ((p.a*p.d:ℕ)+(p.c*p.b:ℕ)) (2*p.b*p.d)
  have h2 := Contains.fraction t (((p.c*p.b:ℕ):ℤ)-(p.a*p.d:ℕ)) (2*p.b*p.d)
  have m := raw_axis t (show degree g.step i ≤ g.order by omega)
  rw [q] at m
  have v := h1.add (h2.product m)
  rw [← h e.1 e.2.1]
  push_cast at v
  exact v

end

#print axioms interpolate
#print axioms Span.normalized
#print axioms raw_axis
#print axioms Axis.encloses
end Erdos1020.Dyad
