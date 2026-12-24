import Erdos1020General.RankThreeSigned

/-! Tables of signed polynomials. A word holds a fixed number of biased lanes.
Its value at a real point does not depend on the base used for evaluation. -/

namespace Erdos1020.RankThree
open Polynomial

variable {f g : ℕ → ℕ} {x y s : ℝ} {B n k c d w h l a : ℕ} {u v : ℤ}

theorem Law.to (a : Law s f x) (e : x = y) : Law s f y := e ▸ a

theorem Law.same (a : Law s f x) (b : Law s f y) : x = y :=
  a.eq b (f 1+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) rfl

theorem Law.pos (h : 0 ≤ s) (a : Law s f x) (p : 0 < f 0) : 0 < x := by
  obtain ⟨F,e,rfl⟩ := a
  rw [e,eval_split,Nat.zero_mul,Nat.add_zero] at p
  rw [at_split]
  have := mul_nonneg h (at_nonneg h F.divX)
  have q : (0:ℝ) < F.coeff 0 := by exact_mod_cast p
  linarith

theorem Rep.neg (u' : Rep s B n c u x) : Rep s B n c (-u) (-x) := by
  obtain ⟨F,G,rfl,rfl,m,p,q⟩ := u'
  exact ⟨G,F,by ring,by ring,by omega,q,p⟩

theorem Rep.sub (a : Rep s B n c u x) (b : Rep s B n d v y) :
    Rep s B n (c+d) (u-v) (x-y) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

/-- A polynomial in the base, with a bound for its degree and coefficient sum. -/
theorem Rep.law (e : ∃ F : ℕ[X], (∀ n, f n = F.eval n) ∧ F.natDegree ≤ k ∧ F.eval 1 ≤ c)
    (a : Law s f x) : Rep s B k c (f B) x := by
  obtain ⟨F,h,p,q⟩ := e
  have := a.same ⟨F,h,rfl⟩
  exact ⟨F,0,by simp [h],by simp [this],by simpa using q,p,by simp⟩

theorem spread_poly (w l a : ℕ) : ∃ F : ℕ[X], (∀ n, spread w l a n = F.eval n) ∧
    F.natDegree ≤ l-1 ∧ F.eval 1 ≤ l*2^w := by
  induction l generalizing a with
  | zero => exact ⟨0,by simp [spread],by simp,by simp⟩
  | succ l ih =>
    obtain ⟨F,e,p,q⟩ := ih (a/2^w)
    refine ⟨C (a%2^w)+X*F,by simp [spread,e],?_,?_⟩
    · cases l with
      | zero =>
        have : F = 0 := by
          apply RankThree.unique (B := F.eval 1+1) (by omega) (by simp)
          rw [← e]; simp [spread]
        simp [this]
      | succ l =>
        refine natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_le_of_le natDegree_X_le p).trans ?_)
        omega
    · have := Nat.mod_lt a (Nat.two_pow_pos w)
      simp only [eval_add,eval_C,eval_mul,eval_X,one_mul]
      nlinarith

theorem bias_poly (h l : ℕ) : ∃ F : ℕ[X], (∀ n, bias n h l = F.eval n) ∧
    F.natDegree ≤ l-1 ∧ F.eval 1 ≤ l*h := by
  induction l with
  | zero => exact ⟨0,by simp [bias],by simp,by simp⟩
  | succ l ih =>
    obtain ⟨F,e,p,q⟩ := ih
    refine ⟨C h+X*F,by simp [bias,e],?_,?_⟩
    · cases l with
      | zero =>
        have : F = 0 := by
          apply RankThree.unique (B := F.eval 1+1) (by omega) (by simp)
          rw [← e]; simp [bias]
        simp [this]
      | succ l =>
        refine natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_le_of_le natDegree_X_le p).trans ?_)
        omega
    · simp only [eval_add,eval_C,eval_mul,eval_X,one_mul]
      nlinarith

noncomputable def biasR (s : ℝ) (h : ℕ) : ℕ → ℝ
  | 0 => 0
  | l+1 => h + s*biasR s h l

theorem bias_law (s : ℝ) (h : ℕ) : ∀ l, Law s (fun n => bias n h l) (biasR s h l)
  | 0 => (Law.const 0).to (by simp [biasR])
  | l+1 => (Law.const h).add (Law.var.mul (bias_law s h l))

/-- The value of a word of `l` lanes of width `w`, each reduced by `h`. -/
noncomputable def signed (s : ℝ) (w h l a : ℕ) : ℝ := real s w l a - biasR s h l

theorem signed_rep (s : ℝ) (B w h l a : ℕ) :
    Rep s B (l-1) (l*2^w+l*h) ((spread w l a B : ℤ)-(bias B h l : ℕ)) (signed s w h l a) :=
  (Rep.law (spread_poly w l a) (real_law s w l a)).sub (Rep.law (bias_poly h l) (bias_law s h l))

/-- The word with every lane equal to the bias has value zero. -/
theorem signed_zero (s : ℝ) (w h l : ℕ) (e : h < 2^w) : signed s w h l (bias (2^w) h l) = 0 := by
  have q (n : ℕ) : spread w l (bias (2^w) h l) n = bias n h l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [bias,spread,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt e,Nat.zero_add,ih,bias]
  have a := real_law s w l (bias (2^w) h l)
  rw [show spread w l (bias (2^w) h l) = fun n => bias n h l from funext q] at a
  rw [signed,a.same (bias_law s h l),sub_self]

#print axioms Law.pos
#print axioms signed_rep
#print axioms signed_zero
end Erdos1020.RankThree
