import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Polynomials and fractions with fixed denominators, for kernel computation.
Coefficients may again be polynomials. -/

set_option linter.unusedSectionVars false
namespace Erdos1020.Tri

/-- An evaluation that respects the operations. -/
structure IsEv {C : Type} [Add C] [Mul C] [Neg C] [Zero C] [One C] (e : C → ℝ) : Prop where
  zero : e 0 = 0
  one : e 1 = 1
  add : ∀ a b, e (a+b) = e a + e b
  mul : ∀ a b, e (a*b) = e a * e b
  neg : ∀ a, e (-a) = - e a

theorem isEv_int : IsEv (fun a : ℤ => (a:ℝ)) :=
  ⟨Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_neg⟩

/-- Polynomials, constant coefficient first. -/
def Po (C : Type) : Type := List C

namespace Po
variable {C : Type}
def add [Add C] : List C → List C → List C
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q
def scale [Mul C] (a : C) : List C → List C
  | [] => []
  | b :: q => a*b :: scale a q
def shift [Zero C] : List C → List C
  | [] => []
  | b :: q => 0 :: b :: q
def mul [Add C] [Mul C] [Zero C] : List C → List C → List C
  | [], _ => []
  | a :: p, q => add (scale a q) (shift (mul p q))
def neg [Neg C] : List C → List C
  | [] => []
  | b :: q => -b :: neg q

instance [Add C] : Add (Po C) := ⟨add⟩
instance [Add C] [Mul C] [Zero C] : Mul (Po C) := ⟨mul⟩
instance [Neg C] : Neg (Po C) := ⟨neg⟩
instance : Zero (Po C) := ⟨([] : List C)⟩
instance [One C] : One (Po C) := ⟨([1] : List C)⟩

noncomputable def ev (e : C → ℝ) (x : ℝ) : List C → ℝ
  | [] => 0
  | a :: p => e a + x * ev e x p

variable [Add C] [Mul C] [Neg C] [Zero C] [One C] {e : C → ℝ} (h : IsEv e) (x : ℝ)
include h
theorem ev_add : ∀ p q, ev e x (add p q) = ev e x p + ev e x q
  | [], q => by simp [add, ev]
  | a :: p, [] => by simp [add, ev]
  | a :: p, b :: q => by simp only [add, ev, h.add, ev_add p q]; ring
theorem ev_scale (a) : ∀ q, ev e x (scale a q) = e a * ev e x q
  | [] => by simp [scale, ev]
  | b :: q => by simp only [scale, ev, h.mul, ev_scale a q]; ring
theorem ev_shift : ∀ q, ev e x (shift q) = x * ev e x q
  | [] => by simp [shift, ev]
  | b :: q => by simp only [shift, ev, h.zero, zero_add]
theorem ev_mul : ∀ p q, ev e x (mul p q) = ev e x p * ev e x q
  | [], q => by simp [mul, ev]
  | a :: p, q => by
    simp only [mul, ev, ev_add h, ev_scale h, ev_shift h, ev_mul p q]; ring
theorem ev_neg : ∀ q, ev e x (neg q) = - ev e x q
  | [] => by simp [neg, ev]
  | b :: q => by simp only [neg, ev, h.neg, ev_neg q]; ring
theorem isEv : IsEv (C := Po C) (ev e x) :=
  ⟨rfl, by show ev e x [1] = 1; simp [ev, h.one], ev_add h x, ev_mul h x, ev_neg h x⟩
end Po

/-- Fractions whose denominators are products of the factors `F`. -/
structure Fr {K : Type} (F : List K) where
  num : K
  den : List Nat

section
variable {K : Type} [Add K] [Mul K] [Neg K] [Zero K] [One K]

def pw (f : K) : Nat → K
  | 0 => 1
  | 1 => f
  | n+1 => f * pw f n

/-- Common denominator and the two missing factors. -/
def join : List K → List Nat → List Nat → List Nat × K × K
  | [], _, _ => ([], 1, 1)
  | _ :: _, [], [] => ([], 1, 1)
  | f :: F, [], n :: b => let j := join F [] b; (n :: j.1, pw f n * j.2.1, j.2.2)
  | f :: F, m :: a, [] => let j := join F a []; (m :: j.1, j.2.1, pw f m * j.2.2)
  | f :: F, m :: a, n :: b => let j := join F a b
    if m = n then (m :: j.1, j.2.1, j.2.2) else
    if m < n then (n :: j.1, pw f (n-m) * j.2.1, j.2.2) else (m :: j.1, j.2.1, pw f (m-n) * j.2.2)

def expo : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | m :: a, n :: b => (m+n) :: expo a b

noncomputable def dv (e : K → ℝ) : List K → List Nat → ℝ
  | f :: F, n :: a => e f ^ n * dv e F a
  | _, _ => 1

variable {e : K → ℝ} (h : IsEv e)
include h
theorem ev_pw (f : K) : ∀ n, e (pw f n) = e f ^ n
  | 0 => by simp [pw, h.one]
  | 1 => by simp [pw]
  | n+2 => by simp only [pw, h.mul, ev_pw f (n+1)]; ring

theorem join_spec : ∀ F a b, dv e F (join F a b).1 = e (join F a b).2.1 * dv e F a ∧
    dv e F (join F a b).1 = e (join F a b).2.2 * dv e F b
  | [], a, b => by simp [join, dv, h.one]
  | f :: F, [], [] => by simp [join, dv, h.one]
  | f :: F, [], n :: b => by
    have ⟨i, j⟩ := join_spec F [] b
    have k : dv e F [] = 1 := by cases F <;> rfl
    rw [k, mul_one] at i
    simp only [join, dv, h.mul, ev_pw h]
    exact ⟨by rw [i]; ring, by rw [j]; ring⟩
  | f :: F, m :: a, [] => by
    have ⟨i, j⟩ := join_spec F a []
    have k : dv e F [] = 1 := by cases F <;> rfl
    rw [k, mul_one] at j
    simp only [join, dv, h.mul, ev_pw h]
    exact ⟨by rw [i]; ring, by rw [j]; ring⟩
  | f :: F, m :: a, n :: b => by
    have ⟨i, j⟩ := join_spec F a b
    simp only [join]
    split_ifs with s t
    · subst s; simp only [dv]; exact ⟨by rw [i]; ring, by rw [j]; ring⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt t
      simp only [dv, h.mul, ev_pw h, show m+k+1-m = k+1 by omega]
      exact ⟨by rw [i]; ring, by rw [j]; ring⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show n < m by omega)
      simp only [dv, h.mul, ev_pw h, show n+k+1-n = k+1 by omega]
      exact ⟨by rw [i]; ring, by rw [j]; ring⟩

omit h in
theorem expo_spec : ∀ F a b, dv e F (expo a b) = dv e F a * dv e F b
  | [], a, b => by simp [dv]
  | f :: F, [], b => by simp [expo, dv]
  | f :: F, m :: a, [] => by simp [expo, dv]
  | f :: F, m :: a, n :: b => by simp only [expo, dv, expo_spec F a b]; ring
omit h in
theorem dv_pos : ∀ F : List K, (∀ f ∈ F, 0 < e f) → ∀ a, 0 < dv e F a
  | [], _, a => by simp [dv]
  | f :: F, _, [] => by simp [dv]
  | f :: F, p, n :: a => by
    simp only [dv]
    exact mul_pos (pow_pos (p f (by simp)) n) (dv_pos F (fun g hg => p g (by simp [hg])) a)
end

namespace Fr
section
variable {C : Type} [Add C] [Mul C] [Neg C] [Zero C] [One C] {F : List (Po C)}
def isz : Po C → Bool := fun p => match (show List C from p) with | [] => true | _ => false
def add (a b : Fr F) : Fr F :=
  if isz a.num then b else if isz b.num then a else
    let j := join F a.den b.den
    ⟨a.num * j.2.1 + b.num * j.2.2, j.1⟩
def mul (a b : Fr F) : Fr F :=
  if isz a.num then ⟨0, []⟩ else if isz b.num then ⟨0, []⟩ else ⟨a.num * b.num, expo a.den b.den⟩
instance : Add (Fr F) := ⟨add⟩
instance : Mul (Fr F) := ⟨mul⟩
instance : Neg (Fr F) := ⟨fun a => ⟨-a.num, a.den⟩⟩
instance : Zero (Fr F) := ⟨⟨0, []⟩⟩
instance : One (Fr F) := ⟨⟨1, []⟩⟩
end
section
variable {C : Type} [Add C] [Mul C] [Neg C] [Zero C] [One C] (F : List (Po C)) (e : Po C → ℝ)
noncomputable def ev (a : Fr F) : ℝ := e a.num / dv e F a.den
variable {e} (h : IsEv e)
include h
theorem isz_ev {p : Po C} (z : isz p = true) : e p = 0 := by
  have : p = 0 := by
    change List C at p
    cases p with
    | nil => rfl
    | cons a p => simp [isz] at z
  rw [this, h.zero]
omit h in
theorem dv_nil : dv e F [] = 1 := by cases F <;> rfl
theorem isEv (p : ∀ f ∈ F, 0 < e f) : IsEv (ev F e) := by
  have np (a) : dv e F a ≠ 0 := (dv_pos F p a).ne'
  refine ⟨?_, ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · show e 0 / _ = 0
    rw [h.zero, zero_div]
  · show e 1 / dv e F [] = 1
    rw [h.one, dv_nil, div_one]
  · show ev F e (add a b) = _
    unfold add
    split_ifs with s t
    · unfold ev; rw [isz_ev h s, zero_div, zero_add]
    · unfold ev; rw [isz_ev h t, zero_div, add_zero]
    · have ⟨i, j⟩ := join_spec h F a.den b.den
      have m := np (join F a.den b.den).1
      unfold ev
      simp only [h.add, h.mul]
      rw [add_div]
      have q1 := left_ne_zero_of_mul (i ▸ m)
      have q2 := left_ne_zero_of_mul (j ▸ m)
      congr 1
      · rw [i]; field_simp
      · rw [j]; field_simp
  · show ev F e (mul a b) = _
    unfold mul
    split_ifs with s t
    · unfold ev; rw [isz_ev h s, zero_div, zero_mul, show e (Fr.num ⟨0, []⟩) = 0 from h.zero, zero_div]
    · unfold ev; rw [isz_ev h t, zero_div, mul_zero, show e (Fr.num ⟨0, []⟩) = 0 from h.zero, zero_div]
    · unfold ev; simp only [h.mul, expo_spec]; rw [mul_div_mul_comm]
  · show e (-a.num) / _ = _
    rw [h.neg, neg_div]; rfl
end
end Fr
#print axioms Fr.isEv
end Erdos1020.Tri
