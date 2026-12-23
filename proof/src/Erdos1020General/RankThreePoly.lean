import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact polynomial identities from a single evaluation. A polynomial with
natural coefficients is determined by its value at any integer larger than
its value at one. All kernel arithmetic of the rank-three proofs is done on
such values, and `Law` transfers the result to every real point. -/

namespace Erdos1020.RankThree
open Polynomial

variable {f g : ℕ → ℕ} {x y s : ℝ} {B : ℕ}

noncomputable def at_ (s : ℝ) (F : ℕ[X]) : ℝ := F.eval₂ (Nat.castRingHom ℝ) s

@[simp] theorem at_add (s : ℝ) (F G : ℕ[X]) : at_ s (F+G) = at_ s F + at_ s G := eval₂_add _ _
@[simp] theorem at_mul (s : ℝ) (F G : ℕ[X]) : at_ s (F*G) = at_ s F * at_ s G := eval₂_mul _ _
@[simp] theorem at_C (s : ℝ) (n : ℕ) : at_ s (C n) = n := by simp [at_]
@[simp] theorem at_cast (s : ℝ) (n : ℕ) : at_ s (n : ℕ[X]) = n := at_C s n
@[simp] theorem at_X (s : ℝ) : at_ s X = s := by simp [at_]
@[simp] theorem at_zero (s : ℝ) : at_ s 0 = 0 := by simp [at_]

theorem at_nonneg (h : 0 ≤ s) (F : ℕ[X]) : 0 ≤ at_ s F := by
  rw [at_,eval₂_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h _)

theorem split (F : ℕ[X]) : F = F.divX * X + C (F.coeff 0) := (divX_mul_X_add F).symm

theorem eval_split (F : ℕ[X]) (n : ℕ) : F.eval n = F.coeff 0 + n * F.divX.eval n := by
  conv_lhs => rw [split F]
  simp; ring

theorem at_split (F : ℕ[X]) (s : ℝ) : at_ s F = F.coeff 0 + s * at_ s F.divX := by
  conv_lhs => rw [split F,at_add,at_mul,at_X,at_C]
  ring

theorem unique {F G : ℕ[X]} (hF : F.eval 1 < B) (hG : G.eval 1 < B)
    (e : F.eval B = G.eval B) : F = G := by
  obtain ⟨n,hn⟩ : ∃ n, F.natDegree ≤ n ∧ G.natDegree ≤ n :=
    ⟨max F.natDegree G.natDegree,le_max_left _ _,le_max_right _ _⟩
  induction n generalizing F G with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hn.1,eq_C_of_natDegree_le_zero hn.2] at e ⊢
    simpa using e
  | succ n ih =>
    rw [eval_split] at hF hG
    have pos : 0 < B := by omega
    rw [eval_split F,eval_split G] at e
    have a : F.coeff 0 = G.coeff 0 := by
      have q := congrArg (· % B) e
      simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show F.coeff 0 < B by omega),
        Nat.mod_eq_of_lt (show G.coeff 0 < B by omega)] using q
    have b : F.divX.eval B = G.divX.eval B := by
      rw [a] at e
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e)
    rw [split F,split G,a,ih (by omega) (by omega) b]
    simp only [natDegree_divX_eq_natDegree_tsub_one]
    omega

/-- The function `f` is a polynomial with natural coefficients and `x` is its value at `s`. -/
def Law (s : ℝ) (f : ℕ → ℕ) (x : ℝ) : Prop :=
  ∃ F : ℕ[X], (∀ n, f n = F.eval n) ∧ x = at_ s F

namespace Law

theorem const (n : ℕ) : Law s (fun _ => n) n := ⟨C n,by simp,(at_C s n).symm⟩
theorem var : Law s (fun n => n) s := ⟨X,by simp,by simp⟩
theorem add (a : Law s f x) (b : Law s g y) : Law s (fun n => f n + g n) (x+y) := by
  obtain ⟨F,h,rfl⟩ := a; obtain ⟨G,k,rfl⟩ := b
  exact ⟨F+G,by simp [h,k],by simp⟩
theorem mul (a : Law s f x) (b : Law s g y) : Law s (fun n => f n * g n) (x*y) := by
  obtain ⟨F,h,rfl⟩ := a; obtain ⟨G,k,rfl⟩ := b
  exact ⟨F*G,by simp [h,k],by simp⟩
theorem pow (a : Law s f x) (k : ℕ) : Law s (fun n => f n ^ k) (x^k) := by
  induction k with
  | zero => simpa using const (s := s) 1
  | succ k ih => simpa only [pow_succ] using ih.mul a

theorem nonneg (h : 0 ≤ s) (a : Law s f x) : 0 ≤ x := by
  obtain ⟨F,_,rfl⟩ := a
  exact at_nonneg h F

/-- Equality at one large integer is equality at every real point. -/
theorem eq (a : Law s f x) (b : Law s g y) (B : ℕ)
    (hf : f 1 < B) (hg : g 1 < B) (e : f B = g B) : x = y := by
  obtain ⟨F,h,rfl⟩ := a; obtain ⟨G,k,rfl⟩ := b
  rw [h] at hf e; rw [k] at hg e
  rw [unique hf hg e]

end Law

/-- Digits of `a` in base `2^w`, used as the coefficients of a polynomial in `n`. -/
def spread (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, a, n => a % 2^w + n * spread w f (a / 2^w) n

theorem spread_law (s : ℝ) (w f a : ℕ) : ∃ x, Law s (spread w f a) x := by
  induction f generalizing a with
  | zero => exact ⟨_,Law.const 0⟩
  | succ f ih =>
    obtain ⟨x,h⟩ := ih (a / 2^w)
    exact ⟨_,(Law.const (a % 2^w)).add (Law.var.mul h)⟩

noncomputable def real (s : ℝ) (w f a : ℕ) : ℝ := (spread_law s w f a).choose
theorem real_law (s : ℝ) (w f a : ℕ) : Law s (spread w f a) (real s w f a) :=
  (spread_law s w f a).choose_spec

#print axioms unique
#print axioms Law.eq
#print axioms real_law
end Erdos1020.RankThree
