import Erdos1020General.DyadBall

/-! Bound the error of any candidate reciprocal by multiplying it back. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

variable {g : Grid} {t : Site g} {a b : Ball}

theorem chosen_fits (g : Grid) (z : ℤ) : Fits g g.order (Ball.chosen g z) := by
  intro p hp
  exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem inverse_bound {l n : ℕ} (u : 0 < l)
    (lo : (l:ℝ) ≤ unit * |x|)
    (r : (unit:ℝ) * |1 - x * (v/unit)| ≤ n) :
    |(unit:ℝ) * x⁻¹ - v| ≤ (ceiling (n*unit) l : ℝ) := by
  have lp : 0 < (l:ℝ) := by positivity
  have nx : x ≠ 0 := by
    intro e; rw [e,abs_zero,mul_zero] at lo; linarith
  have eq : |(unit:ℝ)*x⁻¹-v| * |x| = unit * |1-x*(v/unit)| := by
    rw [← abs_mul,← abs_of_pos unit_pos,← abs_mul]
    congr 1
    rw [abs_of_pos unit_pos]
    have := unit_pos
    field_simp
  apply le_of_mul_le_mul_right _ lp
  calc
    _ ≤ |(unit:ℝ)*x⁻¹-v| * (unit * |x|) := mul_le_mul_of_nonneg_left lo (abs_nonneg _)
    _ = (unit * |1-x*(v/unit)|) * unit := by rw [mul_comm (unit:ℝ) |x|,← mul_assoc,eq]
    _ ≤ (n:ℝ)*unit := mul_le_mul_of_nonneg_right r unit_pos.le
    _ ≤ _ := by simpa only [Nat.cast_mul] using (ceiling_real (a := n*unit) u)

namespace Contains

theorem radius (h : Contains t a x) (ok : a.ok = true) (b : a.data.safe = true) :
    let l := a.data.read g.step g.order
    |(unit:ℝ) * x - (centre l:ℝ)| ≤ a.err + (size l:ℝ) - (centre l).natAbs := by
  obtain ⟨p,hp,w⟩ := h ok
  have e := t.radius (a.data.read g.step g.order)
  rw [hp.read b] at e
  have u := (abs_add_le _ _).trans (add_le_add w e)
  rw [sub_add_sub_cancel] at u
  linarith

theorem low (h : Contains t a x) (ok : a.ok = true) (b : a.data.safe = true) :
    (Ball.lower g a:ℝ) ≤ unit * |x| := by
  let l := a.data.read g.step g.order
  by_cases u : size l + a.err ≤ 2*(centre l).natAbs
  · have w := h.radius ok b
    change ((2*(centre l).natAbs - (size l + a.err) : ℕ):ℝ) ≤ _
    rw [Nat.cast_sub u]
    push_cast
    have e := abs_add_le ((unit:ℝ)*x) ((centre l:ℝ) - unit*x)
    rw [add_sub_cancel,abs_mul,abs_of_pos unit_pos,abs_sub_comm] at e
    dsimp only at w
    change |(unit:ℝ)*x - (centre l:ℝ)| ≤ a.err+(size l:ℝ)-(centre l).natAbs at w
    rw [cast_abs] at e
    linarith
  · have z : Ball.lower g a = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge u)
    simp [z,show (0:ℝ) ≤ unit * |x| by positivity]

theorem norm (h : Contains t a x) (ok : a.ok = true) (b : a.data.safe = true) :
    (unit:ℝ) * |x| ≤ Ball.norm g a := by
  obtain ⟨p,hp,w⟩ := h ok
  have e := t.bound (a.data.read g.step g.order)
  rw [hp.read b] at e
  have u := (abs_add_le _ _).trans (add_le_add e w)
  rw [add_sub_cancel,abs_mul,abs_of_pos unit_pos] at u
  simpa only [Ball.norm,Nat.cast_add] using u

theorem exact_candidate (t : Site g) (z : ℤ) :
    Contains t (Ball.candidate g z) (eval t.mon (Ball.chosen g z)/unit) := by
  intro _
  refine ⟨_,Rep.of_digits (chosen_fits g z) t,?_⟩
  rw [mul_div_cancel₀ _ unit_pos.ne',sub_self,abs_zero]
  positivity

theorem accept_inverse (h : Contains t a x) (z : ℤ) :
    Contains t (Ball.acceptInverse g a z) x⁻¹ := by
  have hc := exact_candidate t z
  have hp := (literal t 1).sub (h.product hc)
  rw [Nat.cast_one] at hp
  unfold Ball.acceptInverse
  dsimp only
  split
  · rename_i e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    have X := h.low e.1.1.1.1 e.1.1.1.2
    have Y := hp.norm e.1.1.2 e.1.2
    intro _
    exact ⟨_,Rep.of_digits (chosen_fits g z) t,inverse_bound e.2 X Y⟩
  exact reject _ _

theorem inverse (h : Contains t a x) : Contains t (Ball.inverse g a) x⁻¹ :=
  h.accept_inverse _

theorem div (h : Contains t a x) (q : Contains t b y) :
    Contains t (Ball.div g a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.product q.inverse

theorem tight (h : Contains t a x) : Contains t (Ball.tight g a) x := by
  unfold Ball.tight
  split
  · rename_i ok
    have w := Bool.and_eq_true_iff.mp ok
    dsimp only
    split
    · rename_i e
      obtain ⟨v,hv,b⟩ := h w.1
      have u := Rep.of_digits (chosen_fits g a.data.z) t
      have j := u.read (decide_eq_true e.2)
      rw [Packed.read,e.1] at j
      have m := hv.read w.2
      rw [Packed.read,j] at m
      rw [← m] at b
      exact fun _ => ⟨_,u,b⟩
    exact reject _ _
  exact reject _ _

end Contains

#print axioms inverse_bound
#print axioms Contains.radius
#print axioms Contains.low
#print axioms Contains.norm
#print axioms Contains.accept_inverse
#print axioms Contains.div
#print axioms Contains.tight
end Erdos1020.Dyad
