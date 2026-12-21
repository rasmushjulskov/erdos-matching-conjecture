import Erdos1020General.PencilConnect

/-! Positive-denominator arithmetic with a zero denominator to propagate failed divisions. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

structure Frac where
  l : ℕ
  r : ℕ
  d : ℕ

namespace Frac

def num (v : ℕ) : Frac := ⟨v,0,1⟩
def add (a b : Frac) : Frac := ⟨a.l*b.d+a.d*b.l,a.r*b.d+a.d*b.r,a.d*b.d⟩
def neg (a : Frac) : Frac := ⟨a.r,a.l,a.d⟩
def sub (a b : Frac) : Frac := add a (neg b)
def mul (a b : Frac) : Frac := ⟨a.l*b.l+a.r*b.r,a.l*b.r+a.r*b.l,a.d*b.d⟩
def div (a b : Frac) : Frac :=
  ⟨a.l*b.d,a.r*b.d,if b.d = 0 then 0 else a.d*(b.l-b.r)⟩
def pos (a : Frac) : Bool := decide (0 < a.d ∧ a.r < a.l)

instance : Arithmetic Frac := ⟨num,add,sub,mul,div,neg,fun a => mul a a⟩

def Exact (a : Frac) (x : ℝ) : Prop := 0 < a.d → (a.d:ℝ)*x = (a.l:ℝ)-a.r

variable {a b : Frac} {x y : ℝ}

theorem exact_num (n : ℕ) : Exact (num n) (n:ℝ) := by simp [Exact,num]

theorem Exact.add (p : a.Exact x) (q : b.Exact y) : (a.add b).Exact (x+y) := by
  intro u
  have h := Nat.pos_of_mul_pos_right (show 0 < a.d*b.d from u)
  have k := Nat.pos_of_mul_pos_left (show 0 < a.d*b.d from u)
  simp only [Frac.add,Nat.cast_mul,Nat.cast_add]
  linear_combination (b.d:ℝ) * p h + (a.d:ℝ) * q k

theorem Exact.neg (p : a.Exact x) : a.neg.Exact (-x) := by
  intro u
  simp only [Frac.neg]
  linarith only [p u]

theorem Exact.sub (p : a.Exact x) (q : b.Exact y) : (a.sub b).Exact (x-y) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Exact.mul (p : a.Exact x) (q : b.Exact y) : (a.mul b).Exact (x*y) := by
  intro u
  have h := Nat.pos_of_mul_pos_right (show 0 < a.d*b.d from u)
  have k := Nat.pos_of_mul_pos_left (show 0 < a.d*b.d from u)
  simp only [Frac.mul,Nat.cast_mul,Nat.cast_add]
  rw [mul_mul_mul_comm,p h,q k]
  ring

theorem Exact.div (p : a.Exact x) (q : b.Exact y) : (a.div b).Exact (x/y) := by
  intro u
  simp only [Frac.div] at u ⊢
  split_ifs at u ⊢ with h
  · exact False.elim (Nat.lt_irrefl _ u)
  have e := Nat.pos_of_mul_pos_right u
  have f := Nat.pos_of_mul_pos_left u
  have t := q (Nat.pos_of_ne_zero h)
  have w : b.r < b.l := by omega
  have z : 0 < (b.l:ℝ)-b.r := sub_pos.mpr (by exact_mod_cast w)
  have yy : y ≠ 0 := by
    intro hy
    rw [hy,mul_zero] at t
    exact z.ne' t.symm
  rw [Nat.cast_mul,Nat.cast_sub w.le,← t,Nat.cast_mul,Nat.cast_mul]
  field_simp
  linear_combination p e

theorem Exact.positive (p : a.Exact x) (t : a.pos = true) : 0 < x := by
  rw [pos,decide_eq_true_eq] at t
  have d : 0 < (a.d:ℝ) := by exact_mod_cast t.1
  apply pos_of_mul_pos_right _ d.le
  rw [p t.1]
  exact sub_pos.mpr (by exact_mod_cast t.2)

theorem sound : Sound Exact where
  number i := by rw [realNumber_eq]; exact exact_num i
  plus p q := p.add q
  minus p q := p.sub q
  times p q := p.mul q
  ratio p q := p.div q
  opposite p := p.neg
  square p := by rw [sq]; exact p.mul p

end Frac

#print axioms Frac.Exact.positive
#print axioms Frac.sound
end Erdos1020.Slice.Traces.Pencil.Calc
