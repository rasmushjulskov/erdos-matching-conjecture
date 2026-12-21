import Erdos1020General.PencilDivide

/-! Fixed precision bounds with a natural number on each side of the signed center. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

structure Ball where
  l : ℕ
  r : ℕ
  e : ℕ
  ok : Bool

namespace Ball
def unit : ℕ := 79228162514264337593543950336
def one (n : ℕ) : Ball := ⟨unit*n,0,0,true⟩
def span : Ball := ⟨0,0,unit,true⟩
def add (a b : Ball) : Ball := ⟨a.l+b.l,a.r+b.r,a.e+b.e,a.ok && b.ok⟩
def neg (a : Ball) : Ball := ⟨a.r,a.l,a.e,a.ok⟩
def sub (a b : Ball) : Ball := add a (neg b)
def gap (x y : ℕ) := x-y+(y-x)
def mul (a b : Ball) : Ball :=
  let v := a.l*b.l + a.r*b.r
  let w := a.l*b.r + a.r*b.l
  let e := a.e*(gap b.l b.r+b.e) + gap a.l a.r*b.e
  ⟨v/unit,w/unit,e/unit+2,a.ok && b.ok⟩
def div (a b : Ball) : Ball :=
  let d := b.l-b.r
  let l := unit*a.l/d
  let r := unit*a.r/d
  let e := unit*a.e + gap l r*b.e + d
  ⟨l,r,e/(d-b.e)+1,a.ok && b.ok && decide (b.e < d)⟩

instance : Arithmetic Ball := ⟨one,add,sub,mul,div,neg,fun a => mul a a⟩
def pos (a : Ball) := a.ok && decide (a.e+a.r < a.l)

noncomputable def center (a : Ball) : ℝ := (a.l:ℝ)-a.r
def Fits (a : Ball) (x : ℝ) : Prop := a.ok = true → |unit*x-a.center| ≤ a.e

theorem scale : (unit:ℝ) = 2^96 := by norm_num [unit]
theorem unit_pos : 0 < (unit:ℝ) := by rw [scale]; positivity

theorem abs_gap (x y : ℕ) : (gap x y : ℝ) = |(x:ℝ)-y| := by
  rcases Nat.le_total x y with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [gap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem floor_bounds (a d : ℕ) (h : 0 < d) :
    0 ≤ (a:ℝ)-d*((a/d:ℕ):ℝ) ∧ (a:ℝ)-d*((a/d:ℕ):ℝ) ≤ d := by
  have t : a % d + d*(a/d) = a := Nat.mod_add_div a d
  have e : (a:ℝ)-d*((a/d:ℕ):ℝ) = ((a%d:ℕ):ℝ) := by
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast t.symm)
  rw [e]
  exact ⟨by positivity,by exact_mod_cast (Nat.mod_lt a h).le⟩

theorem upper (a d : ℕ) (h : 0 < d) : (a:ℝ) ≤ d*((a/d+1:ℕ):ℝ) := by
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [(floor_bounds a d h).2]

theorem rounding (a b d : ℕ) (h : 0 < d) :
    |((a:ℝ)-b) - d*(((a/d:ℕ):ℝ)-((b/d:ℕ):ℝ))| ≤ d := by
  have p := floor_bounds a d h
  have q := floor_bounds b d h
  rw [abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

variable {a b : Ball} {x y : ℝ}

theorem one_fits (n : ℕ) : (one n).Fits (n:ℝ) := by simp [one,Fits,center]

theorem span_fits (h : |x| ≤ 1) : span.Fits x := by
  intro _
  simpa only [span,center,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos unit_pos] using
    (mul_le_of_le_one_right unit_pos.le h)

theorem Fits.add (u : a.Fits x) (v : b.Fits y) : (a.add b).Fits (x+y) := by
  intro e
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp e
  have eq : (a.add b).center = a.center+b.center := by
    simp only [center,Ball.add,Nat.cast_add]
    ring
  rw [eq,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (u i) (v j)).trans_eq (Nat.cast_add _ _).symm)

theorem Fits.neg (u : a.Fits x) : a.neg.Fits (-x) := by
  intro i
  have e : a.neg.center = -a.center := by simp [center,Ball.neg]
  rw [e,mul_neg,neg_sub_neg,abs_sub_comm]
  exact u i

theorem Fits.sub (u : a.Fits x) (v : b.Fits y) : (a.sub b).Fits (x-y) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

theorem Fits.strict (u : a.Fits x) (v : a.pos = true) : 0 < x := by
  simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at v
  have e := (abs_le.mp (u v.1)).1
  have f : (a.e:ℝ)+a.r < a.l := by exact_mod_cast v.2
  unfold center at e
  exact pos_of_mul_pos_right (show 0 < unit*x by linarith only [e,f]) unit_pos.le

end Ball

#print axioms Ball.abs_gap
#print axioms Ball.rounding
#print axioms Ball.Fits.add
#print axioms Ball.Fits.strict
end Erdos1020.Slice.Traces.Pencil.Calc
