import Erdos1020General.SectionTest

/-! Affine interpolation and the binary quadratic test. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

def Flat (f : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, f ((1-t)*x+t*y) = (1-t)*f x+t*f y

namespace Flat

variable {f g : ℝ → ℝ} {a b e : ℝ}

theorem ident : Flat (fun x => x) := fun _ _ _ => rfl
theorem const (a : ℝ) : Flat (fun _ => a) := by
  intro x y t
  ring

theorem add (h : Flat f) (j : Flat g) : Flat (fun x => f x + g x) := by
  intro x y t
  dsimp only
  rw [h,j]
  ring

theorem sub (h : Flat f) (j : Flat g) : Flat (fun x => f x - g x) := by
  intro x y t
  dsimp only
  rw [h,j]
  ring

theorem left {c : ℝ} (h : Flat f) : Flat (fun x => c*f x) := by
  intro x y t
  dsimp only
  rw [h]
  ring

theorem right {c : ℝ} (h : Flat f) : Flat (fun x => f x*c) := by
  intro x y t
  dsimp only
  rw [h]
  ring

theorem div {c : ℝ} (h : Flat f) : Flat (fun x => f x/c) := by
  intro x y t
  dsimp only
  rw [h]
  ring

theorem pair (h : Flat f) (x : ℝ) : f x = (1-x)*f 0+x*f 1 := by
  simpa only [mul_zero,zero_add,mul_one] using h 0 1 x

theorem positive (h : Flat f) (lo : a ≤ e) (hi : e ≤ b) (x : 0 < f a) (y : 0 < f b) :
    0 < f e := by
  rcases lo.eq_or_lt with rfl | l
  · exact x
  have p := sub_pos.mpr (l.trans_le hi)
  let t := (e-a)/(b-a)
  have ht : 0 < t := div_pos (sub_pos.mpr l) p
  have hu : t ≤ 1 := (div_le_one p).mpr (by linarith only [hi])
  have eq : e = (1-t)*a+t*b := by
    unfold t
    field_simp
    ring
  rw [eq,h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) x.le) (mul_pos ht y)

theorem negative (h : Flat f) (lo : a ≤ e) (hi : e ≤ b) (x : f a < 0) (y : f b < 0) :
    f e < 0 :=
  sub_pos.mp (((const 0).sub h).positive lo hi (sub_pos.mpr x) (sub_pos.mpr y))

end Flat

theorem quadratic {A B D x y : ℝ} (s : Quad A B D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (t : 0 < x+y) :
    0 < A*x^2+B*x*y+D*y^2 := by
  obtain ⟨a,d,m⟩ := s
  rcases hy.eq_or_lt with h | h
  · subst y
    simp only [add_zero] at t
    simpa using mul_pos a (pow_pos t 2)
  rcases m with g | g
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg a.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg g.le hx) hy)) (mul_pos d (pow_pos h _))
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 4*A)
  have p := mul_pos (sub_pos.mpr g) (pow_pos h 2)
  linarith only [sq_nonneg (2*A*x+B*y),p]

theorem diagonal {f : ℝ → ℝ → ℝ} (l : ∀ i, Flat (f i)) (r : ∀ j, Flat (fun i => f i j))
    (q : Quad (f 0 0) (f 0 1+f 1 0) (f 1 1)) {i : ℝ} (h : 0 ≤ i) (k : i ≤ 1) :
    0 < f i i := by
  have p := quadratic q (sub_nonneg.mpr k) h (by linarith)
  rw [(r i).pair i,(l 0).pair i,(l 1).pair i]
  linarith only [p]

#print axioms Flat.positive
#print axioms Flat.negative
#print axioms quadratic
#print axioms diagonal
end
end Erdos1020.Slice.Ordered.Sections
