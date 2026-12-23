module
public import Mathlib.Tactic

/-! Unnormalized Bernstein arithmetic. A list of length n+1 represents
a homogeneous form in (1-t,t) of degree n. List indices start at zero.
Padding at the right multiplies by a power of (1-t). -/

@[expose] public section
noncomputable section
namespace Erdos1020.Slice.LinkPrice.Homogeneous

def value (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::as => a*(1-t)^as.length+t*value t as

def scale (u : ℤ) (xs : List ℤ) := xs.map fun x => u*x
def plus (xs ys : List ℤ) := xs.zipWith (· + ·) ys
def pad (xs : List ℤ) (n : ℕ) := xs ++ List.replicate n 0

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | [a], ys => scale a ys
  | a::b::xs, ys =>
    plus (scale a (pad ys (xs.length+1))) (0 :: times (b::xs) ys)

variable {xs ys : List ℤ} {t : ℝ}

@[simp] theorem scale_length (u : ℤ) (xs : List ℤ) :
    (scale u xs).length = xs.length := by simp [scale]

@[simp] theorem pad_length (xs : List ℤ) (n : ℕ) :
    (pad xs n).length = xs.length+n := by simp [pad]

theorem times_length (a : ℤ) (xs ys : List ℤ) :
    (times (a::xs) ys).length = ys.length+xs.length := by
  induction xs generalizing a with
  | nil => simp [times]
  | cons b xs ih =>
    simp only [times,plus,List.length_zipWith,scale_length,pad_length,List.length_cons,ih]
    simp [Nat.add_assoc]

theorem value_scale (t : ℝ) (u : ℤ) (xs : List ℤ) :
    value t (scale u xs) = u*value t xs := by
  induction xs with
  | nil => simp [scale,value]
  | cons x xs ih =>
    rw [show scale u (x::xs) = (u*x)::scale u xs from rfl,value,scale_length,ih,value,Int.cast_mul]
    ring

theorem value_plus (h : xs.length = ys.length) :
    value t (plus xs ys) = value t xs+value t ys := by
  induction xs generalizing ys with
  | nil => simp only [List.length_nil] at h; simp [List.length_eq_zero_iff.mp h.symm,plus,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have l := Nat.succ.inj h
      rw [show plus (x::xs) (y::ys) = (x+y)::plus xs ys from rfl,value,ih l,value,value]
      simp only [plus,List.length_zipWith,l,min_self,Int.cast_add]
      ring

theorem value_pad (t : ℝ) (xs : List ℤ) (n : ℕ) :
    value t (pad xs n) = (1-t)^n*value t xs := by
  induction xs with
  | nil =>
    simp only [pad,List.nil_append,value,mul_zero]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value,ih]
  | cons x xs ih =>
    rw [show pad (x::xs) n = x::pad xs n from rfl,value,pad_length,ih,value,pow_add]
    ring

theorem value_times (t : ℝ) (xs ys : List ℤ) :
    value t (times xs ys) = value t xs*value t ys := by
  induction xs with
  | nil => simp [times,value]
  | cons x xs ih =>
    cases xs with
    | nil => simp [times,value_scale,value]
    | cons y ys' =>
      rw [times,value_plus (by simp [times_length,Nat.add_assoc]),value_scale,value_pad,
        value,ih,Int.cast_zero]
      conv_rhs => rw [value,List.length_cons]
      ring

theorem positive (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (ne : xs ≠ [])
    (p : ∀ x ∈ xs, 0 < x) : 0 < value t xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have u : 0 < (x:ℝ) := by exact_mod_cast p x List.mem_cons_self
    rw [value]
    cases xs with
    | nil => simpa [value] using u
    | cons y ys =>
      have v := ih (List.cons_ne_nil _ _) (fun a h => p a (List.mem_cons_of_mem _ h))
      rcases t₁.eq_or_lt with rfl|a
      · simpa using v
      exact add_pos_of_pos_of_nonneg (mul_pos u (pow_pos (sub_pos.mpr a) _)) (mul_nonneg t₀ v.le)

#print axioms value_times
#print axioms positive
end Erdos1020.Slice.LinkPrice.Homogeneous
