import Erdos1020General.DyadPayment

/-! Use the constant coordinate and the positive lower bound on the variance. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

noncomputable section

variable {g : Grid} {t : Site g} {a b : Ball} {p q : Packed}

theorem Rep.top (h : Rep t d p x) (ok : p.safe = true) :
    x ≤ (p.top g.step d : ℝ) := by
  have v := t.ceiling (p.read g.step d)
  rw [h.read ok] at v
  simpa [Packed.top] using v

theorem Rep.mass (h : Rep t d p x) (ok : p.safe = true) :
    |x| ≤ size (p.read g.step d) := by
  have v := t.bound (p.read g.step d)
  rw [h.read ok] at v
  exact v

def Ceiling (r : Score) (x : ℝ) := r.ok = true → (unit:ℝ)*x ≤ r.val

namespace Ceiling

variable {w w' : Score}

theorem zero : Ceiling Score.zero 0 := by simp [Ceiling,Score.zero]

theorem add (h : Ceiling w x) (f : Ceiling w' y) : Ceiling (w.add w') (x+y) := by
  intro ok
  have e := Bool.and_eq_true_iff.mp ok
  simp only [Score.add,Int.cast_add,mul_add]
  exact add_le_add (h e.1) (f e.2)

theorem scale (h : Ceiling w x) (n : ℕ) : Ceiling (w.scale n) (n*x) := by
  intro ok
  simp only [Score.scale,Int.cast_mul,Int.cast_natCast]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h ok) (by positivity)

theorem cost (h : Captures t d a x) (e : |y| ≤ (k:ℝ)) :
    Ceiling (Score.cost g.step d k a) (y*x) := by
  intro ok
  have z : a.ok = true ∧ a.data.safe = true := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,hp,u⟩ := h z.1
  have f := (abs_add_le _ _).trans (add_le_add (hp.mass z.2) u)
  rw [add_sub_cancel] at f
  simp only [Score.cost,Int.cast_natCast]
  simp only [Nat.cast_mul,Nat.cast_add]
  rw [mul_left_comm]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul e f (abs_nonneg _) (by positivity)

theorem constant (h : Captures t d a x) :
    Ceiling ⟨a.data.top g.step d + a.err,a.ok && a.data.safe⟩ x := by
  intro ok
  have u := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,hp,e⟩ := h u.1
  simp only [Int.cast_add,Int.cast_natCast]
  linarith only [hp.top u.2,(abs_le.mp e).2]

theorem improve {p q c s z : ℝ} (n : ℕ) (hn : 0 < n)
    (e : |(unit:ℝ)*x-p| ≤ c) (h : |(unit:ℝ)*y-q| ≤ s)
    (u : q ≤ 0) (a : |z| ≤ (k:ℝ)) (b : 1/(n:ℝ) ≤ z) :
    (unit:ℝ)*(n*(x+z*y)) ≤ p*n+q+(n:ℝ)*(c+k*s) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have uz := mul_le_mul_of_nonpos_right ((div_le_iff₀ npos).mp b) u
  have v : z*((unit:ℝ)*y-q) ≤ k*s := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul a h (abs_nonneg _) (by positivity)
  have w := mul_le_mul_of_nonneg_left (add_le_add (abs_le.mp e).2 v) npos.le
  linarith only [uz,w]

theorem joint {z : ℝ} (hn : 0 < n) (h : Captures t d a x) (l : Captures t d b y)
    (e : |z| ≤ (k:ℝ)) (v : 1/(n:ℝ) ≤ z) :
    Ceiling (Score.main g.step d n k a b) (n*(x+z*y)) := by
  unfold Score.main
  split
  · rename_i negative
    intro ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨p,hp,q⟩ := h ok.1.1.1
    obtain ⟨r,hr,w⟩ := l ok.1.1.2
    have zneg := (hr.top ok.1.2).trans (by exact_mod_cast negative.le : (b.data.top g.step d:ℝ) ≤ 0)
    have m := ((hp.times n).add hr).top ok.2
    rw [Int.cast_natCast] at m
    simp only [Int.cast_add,Int.cast_natCast]
    simp only [Nat.cast_mul,Nat.cast_add]
    exact (improve n hn q w zneg e v).trans (add_le_add m le_rfl)
  exact ((constant h).add (cost l e)).scale n

end Ceiling

end

#print axioms Rep.top
#print axioms Rep.mass
#print axioms Ceiling.cost
#print axioms Ceiling.constant
#print axioms Ceiling.improve
#print axioms Ceiling.joint
end Erdos1020.Dyad
