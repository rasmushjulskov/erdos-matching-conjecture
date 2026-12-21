import Erdos1020General.PencilError

/-! Evaluate short power and geometric sums and the divided logarithm coefficients. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Finset
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

section code
open scoped Arithmetic
open Arithmetic

def total (a : ℕ → α) : ℕ → α
  | 0 => 0
  | n+1 => total a n + a n

def power (a : α) : ℕ → α
  | 0 => 1
  | n+1 => power a n * a

def geometric (a : α) : ℕ → α
  | 0 => 0
  | n+1 => (1+geometric a n)/(1-a)

def faul (a : α) : ℕ → ℕ → α
  | 0, _ => 0
  | t+1, j =>
    (1-total (fun i => A.number (choose (j+1) i)*power a (j-i)*faul a t i) j) / (A.number j+1)

def coefficient (a : α) (j : ℕ) :=
  power (-1:α) (j+1+1)*faul a (j+2) (j+1)*geometric a (j+1)/(A.number j+1)

def initial (a : α) (n : ℕ) :=
  -total (fun i => power a i / (A.number i+1)) (n+1)

def horner (a : α) (f : ℕ → α) (k : ℕ) : ℕ → α
  | 0 => 0
  | n+1 => f k + a*horner a f (k+1) n

def nest (a : α) (i : ℕ) : ℕ → α
  | 0 => 1
  | n+1 => 1+a*nest a (i+1) n/(A.number i+1)

end code

namespace Sound

variable (s : Sound R) {a : α} {x : ℝ}
include s

theorem total {f : ℕ → α} {g : ℕ → ℝ} (n : ℕ) (h : ∀ i, i < n → R (f i) (g i)) :
    R (Calc.total f n) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact s.number 0
  | succ n ih =>
    rw [sum_range_succ]
    exact s.plus (ih fun i hi => h i (by omega)) (h _ (by omega))

theorem power (p : R a x) (n : ℕ) : R (Calc.power a n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.one
  | succ n ih => rw [pow_succ]; exact s.times ih p

theorem geometric (p : R a x) (n : ℕ) : R (Calc.geometric a n) (Parameters.geo x n) := by
  induction n with
  | zero => exact s.number 0
  | succ n ih => exact s.ratio (s.plus s.one ih) (s.minus s.one p)

theorem faul (p : R a x) {t j : ℕ} (hj : j < t) :
    R (Calc.faul a t j) (Parameters.faul x j) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [Calc.faul,Parameters.faul_eq]
    refine s.ratio (s.minus s.one (s.total j fun i hi => ?_)) (s.plus (s.num _) s.one)
    rw [choose_eq]
    exact s.times (s.times (s.num _) (s.power p _)) (ih (by omega))

theorem coefficient (p : R a x) (j : ℕ) :
    R (Calc.coefficient a j) (Parameters.coeff x j) :=
  s.ratio (s.times (s.times (s.power (s.opposite s.one) _)
    (s.faul p (show j+1 < j+2 by omega))) (s.geometric p _)) (s.plus (s.num _) s.one)

theorem initial (p : R a x) (n : ℕ) :
    R (Calc.initial a n) (-(∑ i ∈ range (n+1), x^i/((i:ℝ)+1))) :=
  s.opposite (s.total _ fun i _ => s.ratio (s.power p i) (s.plus (s.num i) s.one))

theorem horner (p : R a x) {f : ℕ → α} {g : ℕ → ℝ} (v : ∀ i, R (f i) (g i)) (k n : ℕ) :
    R (Calc.horner a f k n) (Parameters.horner x g k n) := by
  induction n generalizing k with
  | zero => exact s.number 0
  | succ n ih => exact s.plus (v k) (s.times p (ih (k+1)))

theorem nest (p : R a x) (i n : ℕ) : R (Calc.nest a i n) (Parameters.nest x i n) := by
  induction n generalizing i with
  | zero => exact s.one
  | succ n ih => exact s.plus s.one (s.ratio (s.times p (ih (i+1))) (s.plus (s.num i) s.one))

end Sound

#print axioms Sound.total
#print axioms Sound.faul
#print axioms Sound.coefficient
#print axioms Sound.horner
#print axioms Sound.initial
#print axioms Sound.nest
end Erdos1020.Slice.Traces.Pencil.Calc
