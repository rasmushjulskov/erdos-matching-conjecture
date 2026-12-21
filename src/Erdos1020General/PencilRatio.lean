import Erdos1020General.PencilBall
import Erdos1020General.PencilConnect

/-! The division rule proves the denominator positive before charging the residual. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

namespace Ball

variable {a b : Ball} {x y z : ℝ}

theorem residual {x y A B c D u v : ℝ} (p : 0 < D) (f : |D*x-A| ≤ u)
    (g : |D*y-B| ≤ v) (d : v < B) :
    (B-v) * |D*(x/y)-c| ≤ D*u + |c| *v + |D*A-B*c| := by
  have e : B-v ≤ D*y := by linarith only [(abs_le.mp g).1]
  have h := (sub_pos.mpr d).trans_le e
  have i : y ≠ 0 := right_ne_zero_of_mul h.ne'
  refine (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans ?_
  rw [← abs_of_pos h,← abs_mul]
  rw [show D*y*(D*(x/y)-c) = (D*(D*x-A)+(-c)*(D*y-B)) + (D*A-B*c) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos p]
  exact add_le_add (mul_le_mul_of_nonneg_left f p.le) (mul_le_mul_of_nonneg_left g (abs_nonneg _))

theorem Fits.mul (u : a.Fits x) (v : b.Fits y) : (a.mul b).Fits (x*y) := by
  intro h
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
  let E := a.e*(gap b.l b.r+b.e)+gap a.l a.r*b.e
  have t : |unit*x*(unit*y)-a.center*b.center| ≤ E := by
    have e := Certificate.product_error (u i) (v j) (le_refl _) (le_refl _)
    simp only [E,Nat.cast_add,Nat.cast_mul,abs_gap]
    exact e
  have r : |a.center*b.center-unit*(a.mul b).center| ≤ unit := by
    have f := rounding (a.l*b.l+a.r*b.r) (a.l*b.r+a.r*b.l) unit (by decide)
    rw [show a.center*b.center =
        ((a.l*b.l+a.r*b.r:ℕ):ℝ)-((a.l*b.r+a.r*b.l:ℕ):ℝ) by
          simp only [center,Nat.cast_add,Nat.cast_mul]; ring]
    exact f
  apply le_of_mul_le_mul_left _ unit_pos
  rw [← abs_of_pos unit_pos,← abs_mul,abs_of_pos unit_pos]
  rw [show (unit:ℝ)*(unit*(x*y)-(a.mul b).center) =
      (unit*x*(unit*y)-a.center*b.center) + (a.center*b.center-unit*(a.mul b).center) by ring]
  refine (abs_add_le _ _).trans ((add_le_add t r).trans ?_)
  change (E:ℝ)+unit ≤ unit*((E/unit+2:ℕ):ℝ)
  have f := upper E unit (by decide)
  push_cast at f ⊢
  linarith only [f]

theorem Fits.divide (u : a.Fits x) (v : b.Fits y) (e : y ≠ 0 → z = x/y) :
    (a.div b).Fits z := by
  intro h
  simp only [Ball.div,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨i,j⟩,k⟩ := h
  let d := b.l-b.r
  let l := unit*a.l/d
  let r := unit*a.r/d
  let E := unit*a.e+gap l r*b.e+d
  have p := v.strict (by simp only [pos,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨j,by omega⟩)
  have pos : 0 < d := by unfold d; omega
  have dc : (d:ℝ) = b.center := Nat.cast_sub (by omega : b.r ≤ b.l)
  have dy : (b.e:ℝ) < b.center := by rw [← dc]; exact_mod_cast k
  have sub : ((d-b.e:ℕ):ℝ) = b.center-b.e := by rw [Nat.cast_sub k.le,dc]
  have r0 : |unit*a.center-b.center*(a.div b).center| ≤ (d:ℝ) := by
    rw [← dc,show (unit:ℝ)*a.center = ((unit*a.l:ℕ):ℝ)-((unit*a.r:ℕ):ℝ) by
      simp only [center,Nat.cast_mul]; ring]
    exact rounding _ _ _ pos
  have r1 : |(a.div b).center| = (gap l r:ℝ) := (abs_gap _ _).symm
  rw [e p.ne']
  apply le_of_mul_le_mul_left _ (sub_pos.mpr dy)
  refine (residual unit_pos (u i) (v j) dy).trans ?_
  have hi := upper E (d-b.e) (Nat.sub_pos_of_lt k)
  rw [sub] at hi
  refine le_trans ?_ hi
  rw [r1]
  simp only [E,Nat.cast_add,Nat.cast_mul]
  exact add_le_add le_rfl r0

theorem closed : Closed Fits where
  number i := by rw [realNumber_eq]; exact one_fits i
  plus p q := p.add q
  minus p q := p.sub q
  times p q := p.mul q
  ratio p q := p.divide q (fun _ => rfl)
  opposite p := p.neg
  square p := by rw [sq]; exact p.mul p
  divide p q e := p.divide q e

theorem bad : (div (one 1) span).pos = false := by decide +kernel

end Ball

abbrev Strip (n : ℕ) := Jet Ball n

def jetCheck (n : ℕ) (p : Data (Strip n)) : Bool :=
  @check _ (Jet.ops Ball.span n) (fun u => (Jet.eval Ball.span n u).pos) p

theorem jet_valid {n : ℕ} {p : Data (Strip n)} {t : ℝ} {q : Parameters.Inputs}
    (ht : |t| ≤ 1) (h : Related (Jet.captures Ball.Fits t n) p (form q))
    (ok : jetCheck n p = true) : Signs q := by
  let _ : Arithmetic (Strip n) := Jet.ops Ball.span n
  exact check_sound (Jet.closed Ball.closed (Ball.span_fits ht) n).toSound
    (pos := fun a => (Jet.eval Ball.span n a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits ht) w).strict) h ok

#print axioms Ball.residual
#print axioms Ball.Fits.divide
#print axioms Ball.closed
#print axioms Ball.bad
#print axioms jet_valid
end Erdos1020.Slice.Traces.Pencil.Calc
