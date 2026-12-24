module
public import Erdos1020General.LinkPriceHomogeneous

/-! A single positive denominator for each homogeneous form.
The zero denominator propagates bad inputs and misaligned degrees.
For addition, use a common multiple to keep integer sizes small. -/

@[expose] public section
noncomputable section
namespace Erdos1020.Slice.LinkPrice.Homogeneous

structure Form where
  xs : List ℤ
  d : ℕ

namespace Form

def add (a b : Form) : Form :=
  let g := a.d.gcd b.d
  let L := b.d/g
  let U := a.d/g
  ⟨plus (scale L a.xs) (scale U b.xs), if a.xs.length = b.xs.length then L*a.d else 0⟩

def neg (a : Form) : Form := ⟨scale (-1) a.xs,a.d⟩
def sub (a b : Form) : Form := a.add b.neg
def mul (a b : Form) : Form := ⟨times a.xs b.xs,a.d*b.d⟩

def good (a : Form) : Bool :=
  decide (0 < a.d) && !a.xs.isEmpty && a.xs.all fun x => decide (0 < x)

def Exact (a : Form) (t x : ℝ) : Prop := 0 < a.d → (a.d:ℝ)*x = value t a.xs

variable {a b : Form} {t x y : ℝ}

theorem equalize (a b : ℕ) : b/(a.gcd b)*a = a/(a.gcd b)*b := by
  let g := a.gcd b
  have u : a/g*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have v : b/g*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  calc
    _ = b/g*(a/g*g) := by rw [u]
    _ = a/g*(b/g*g) := by ring
    _ = _ := by rw [v]

theorem Exact.add (p : a.Exact t x) (q : b.Exact t y) : (a.add b).Exact t (x+y) := by
  intro u
  dsimp only [Form.add] at u ⊢
  split_ifs at u ⊢ with h
  · have j := equalize a.d b.d
    have e := Nat.pos_of_mul_pos_left u
    have k := Nat.pos_of_mul_pos_left (u.trans_eq j)
    rw [value_plus (by simpa only [scale_length] using h),value_scale,value_scale,mul_add]
    conv_lhs =>
      congr
      · rw [Nat.cast_mul,mul_assoc,p e]
      · rw [j,Nat.cast_mul,mul_assoc,q k]
    simp only [Int.cast_natCast]
  exact False.elim (Nat.lt_irrefl _ u)

theorem Exact.neg (p : a.Exact t x) : a.neg.Exact t (-x) := by
  intro u
  dsimp only [Form.neg]
  rw [value_scale,mul_neg,p u]
  simp

theorem Exact.sub (p : a.Exact t x) (q : b.Exact t y) : (a.sub b).Exact t (x-y) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Exact.mul (p : a.Exact t x) (q : b.Exact t y) : (a.mul b).Exact t (x*y) := by
  intro u
  dsimp only [Form.mul] at u ⊢
  rw [Nat.cast_mul,mul_mul_mul_comm,value_times,p (Nat.pos_of_mul_pos_right u),
    q (Nat.pos_of_mul_pos_left u)]

theorem Exact.pos (p : a.Exact t x) (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (g : a.good = true) :
    0 < x := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true] at g
  obtain ⟨⟨d,h⟩,k⟩ := g
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg a.d : (0:ℝ) ≤ a.d)
  rw [p d]
  exact positive t₀ t₁ h k

end Form
#print axioms Form.Exact.add
#print axioms Form.Exact.mul
#print axioms Form.Exact.pos
end Erdos1020.Slice.LinkPrice.Homogeneous
