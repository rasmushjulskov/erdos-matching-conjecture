import Erdos1020General.StampDigits

/-! A mixed radix for the six parameters. The two lower-rank variables
may share one position if at least one of them is absent from both sides. -/

namespace Erdos1020.Stamp
open Symbolic

structure Frame where
  m : ℕ
  r : ℕ
  b : ℕ
  B : ℕ
  deriving Repr

def Frame.slot (w : Frame) (u : Power) :=
  u.m + w.m*(u.r + w.r*(u.b + w.b*(u.B + w.B*(u.bt + u.Bt))))

def Under (u v : Power) : Prop :=
  u.m ≤ v.m ∧ u.r ≤ v.r ∧ u.b ≤ v.b ∧ u.B ≤ v.B ∧
  u.bt ≤ v.bt ∧ u.Bt ≤ v.Bt ∧ u.g ≤ v.g

def hull (u v : Power) : Power :=
  ⟨max u.m v.m, max u.r v.r, max u.b v.b, max u.B v.B,
   max u.bt v.bt, max u.Bt v.Bt, max u.g v.g⟩

def Frame.safe (w : Frame) (v : Power) : Bool :=
  decide (v.m < w.m ∧ v.r < w.r ∧ v.b < w.b ∧ v.B < w.B ∧
    (v.bt = 0 ∨ v.Bt = 0) ∧ v.g = 0)

variable {u v x y : Power} {w : Frame}

theorem under_self (u : Power) : Under u u := by simp [Under]
theorem Under.trans (a : Under u v) (b : Under v x) : Under u x := by
  unfold Under at *
  omega
theorem Under.hull_left (h : Under u v) : Under u (hull v x) := by
  simp only [Under,hull] at *
  omega
theorem Under.hull_right (h : Under u v) : Under u (hull x v) := by
  simp only [Under,hull] at *
  omega
theorem Under.join (h : Under u v) (k : Under x y) :
    Under (u.join x) (v.join y) := by
  simp only [Under,Power.join] at *
  omega

theorem Frame.slot_join (w : Frame) (u v : Power) :
    w.slot (u.join v) = w.slot u + w.slot v := by
  simp only [slot,Power.join]
  ring

theorem pair_eq {a b c d n : ℕ} (p : a < n) (q : c < n)
    (h : a+n*b = c+n*d) : a = c ∧ b = d := by
  have t := congrArg (· % n) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] at t
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt p) (Nat.add_left_cancel h)⟩

theorem Frame.slot_inj (h : w.safe v = true) (a : Under u v) (b : Under x v)
    (e : w.slot u = w.slot x) : u = x := by
  unfold Frame.safe at h
  have hv := of_decide_eq_true h
  unfold Under at a b
  unfold Frame.slot at e
  obtain ⟨em,e⟩ := pair_eq (n := w.m) (by omega) (by omega) e
  obtain ⟨er,e⟩ := pair_eq (n := w.r) (by omega) (by omega) e
  obtain ⟨eb,e⟩ := pair_eq (n := w.b) (by omega) (by omega) e
  obtain ⟨eB,e⟩ := pair_eq (n := w.B) (by omega) (by omega) e
  have m1 : u.bt = x.bt := by omega
  have m2 : u.Bt = x.Bt := by omega
  have m3 : u.g = x.g := by omega
  cases u
  cases x
  simp only [Power.mk.injEq]
  exact ⟨em,er,eb,eB,m1,m2,m3⟩

#print axioms Frame.slot_inj
end Erdos1020.Stamp
