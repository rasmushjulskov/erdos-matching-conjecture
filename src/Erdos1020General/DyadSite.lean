import Erdos1020General.DyadChunks

/-! Kronecker substitution in one or two indeterminates on the unit box. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

/-- The order bound applies to each input before multiplying two enclosures. -/
structure Site (g : Grid) where
  x : ℝ
  y : ℝ
  x_unit : |x| ≤ 1
  y_unit : |y| ≤ 1
  room : g.step = 1 ∨ g.order + g.order < g.step

variable {g : Grid}

def Fits (g : Grid) (d : ℕ) (l : Digits) :=
  ∀ p ∈ l, degree g.step p.1 ≤ d

namespace Site
variable (t : Site g)

noncomputable def mon (t : Site g) (i : ℕ) : ℝ :=
  t.x^(i/g.step) * t.y^(i%g.step)

theorem pos (t : Site g) : 0 < g.step := by
  have := t.room
  omega

@[simp] theorem mon_zero : t.mon 0 = 1 := by simp [mon]

theorem mon_unit (i : ℕ) : |t.mon i| ≤ 1 := by
  rw [mon,abs_mul,abs_pow,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) t.x_unit) (by positivity)
    (pow_le_one₀ (abs_nonneg _) t.y_unit)

theorem sum_shape (t : Site g)
    (r : g.step = 1 ∨ d+e < g.step)
    (a : degree g.step i ≤ d) (b : degree g.step j ≤ e) :
    (i+j)/g.step = i/g.step + j/g.step ∧
    (i+j)%g.step = i%g.step + j%g.step := by
  have h : i%g.step + j%g.step < g.step := by
    rcases r with r|r
    · rw [r,Nat.mod_one,Nat.mod_one]; decide
    exact lt_of_le_of_lt (Nat.add_le_add (le_trans (Nat.le_add_left _ _) a)
      (le_trans (Nat.le_add_left _ _) b)) r
  constructor
  · rw [Nat.add_div t.pos,if_neg (not_le_of_gt h),Nat.add_zero]
  rw [Nat.add_mod,Nat.mod_eq_of_lt h]

theorem mon_add (r : g.step = 1 ∨ d+e < g.step)
    (a : degree g.step i ≤ d) (b : degree g.step j ≤ e) :
    t.mon (i+j) = t.mon i * t.mon j := by
  obtain ⟨h,k⟩ := t.sum_shape r a b
  simp only [mon,h,k,pow_add]
  ring

theorem degree_add (t : Site g) (r : g.step = 1 ∨ d+e < g.step)
    (a : degree g.step i ≤ d) (b : degree g.step j ≤ e) :
    degree g.step (i+j) ≤ d+e := by
  obtain ⟨h,k⟩ := t.sum_shape r a b
  unfold degree at *
  omega

theorem limit (t : Site g) {l : Digits} (h : Fits g d l) :
    Short (d*g.step+1) l := by
  intro p hp
  have a := h p hp
  unfold degree at a
  have m := Nat.mul_le_mul_right g.step a
  rw [Nat.add_mul,Nat.mul_comm (p.1/g.step)] at m
  have b := Nat.le_mul_of_pos_right (p.1%g.step) t.pos
  have c := Nat.div_add_mod p.1 g.step
  omega

theorem bound (l : Digits) : |eval t.mon l| ≤ size l := by
  induction l with
  | nil => simp [eval,size]
  | cons p l ih =>
    rcases p with ⟨i,a⟩
    rw [eval,size,Nat.cast_add]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (t.mon_unit i)).trans_eq (by simp)

theorem radius (l : Digits) :
    |eval t.mon l - (centre l:ℝ)| ≤ (size l:ℝ) - (centre l).natAbs := by
  rw [eval_split,t.mon_zero,mul_one,add_sub_cancel_left]
  have h : |eval (fun i => t.mon (i+1)) (rest l)| ≤ (size (rest l):ℝ) := by
    generalize rest l = r
    induction r with
    | nil => simp [eval,size]
    | cons p r ih =>
      rcases p with ⟨i,a⟩
      rw [eval,size,Nat.cast_add]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (t.mon_unit _)).trans_eq (by simp)
  have w : (centre l).natAbs + size (rest l) ≤ size l := by
    clear h
    induction l with
    | nil => simp [centre,size,rest]
    | cons p l ih =>
      rcases p with ⟨i,a⟩
      cases i <;> simp [rest,size,centre] <;> omega
  have w' : ((centre l).natAbs:ℝ) + size (rest l) ≤ size l := by exact_mod_cast w
  linarith

theorem ceiling (l : Digits) :
    eval t.mon l ≤ (centre l:ℝ) + (size l:ℝ) - (centre l).natAbs := by
  linarith [(abs_le.mp (t.radius l)).2]

end Site

#print axioms Site.sum_shape
#print axioms Site.limit
#print axioms Site.bound
#print axioms Site.ceiling
end Erdos1020.Dyad
