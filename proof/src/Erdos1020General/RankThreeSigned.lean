import Erdos1020General.RankThreePoly

/-! Signed polynomials stored in one integer. The sum of the absolute
coefficients is bounded in advance, so products and sums need no carrying.
`fold` reads the digits once and returns the coefficientwise absolute value. -/

namespace Erdos1020.RankThree
open Polynomial

variable {B n k c d w h f : ℕ} {a b : ℤ} {x y s : ℝ}

/-- `a` is the value at `B` of an integer polynomial of degree at most `n`, with
coefficient sum at most `c`, and `x` is its value at `s`. -/
def Rep (s : ℝ) (B n c : ℕ) (a : ℤ) (x : ℝ) : Prop :=
  ∃ F G : ℕ[X], a = ((F.eval B : ℕ) : ℤ) - (G.eval B : ℕ) ∧ x = at_ s F - at_ s G ∧
    F.eval 1 + G.eval 1 ≤ c ∧ F.natDegree ≤ n ∧ G.natDegree ≤ n

namespace Rep

theorem zero : Rep s B n c 0 0 := ⟨0,0,by simp⟩

theorem weaken (u : Rep s B n c a x) (hn : n ≤ k) (hc : c ≤ d) : Rep s B k d a x := by
  obtain ⟨F,G,e,v,m,p,q⟩ := u
  exact ⟨F,G,e,v,m.trans hc,p.trans hn,q.trans hn⟩

theorem add (u : Rep s B n c a x) (v : Rep s B n d b y) :
    Rep s B n (c+d) (a+b) (x+y) := by
  obtain ⟨F,G,rfl,rfl,m,p,q⟩ := u; obtain ⟨H,K,rfl,rfl,m',p',q'⟩ := v
  refine ⟨F+H,G+K,by simp only [eval_add]; push_cast; ring,by simp only [at_add]; ring,
    by simp only [eval_add]; omega,natDegree_add_le_of_degree_le p p',
    natDegree_add_le_of_degree_le q q'⟩

theorem mul (u : Rep s B n c a x) (v : Rep s B k d b y) :
    Rep s B (n+k) (c*d) (a*b) (x*y) := by
  obtain ⟨F,G,rfl,rfl,m,p,q⟩ := u; obtain ⟨H,K,rfl,rfl,m',p',q'⟩ := v
  refine ⟨F*H+G*K,F*K+G*H,by simp only [eval_add,eval_mul]; push_cast; ring,
    by simp only [at_add,at_mul]; ring,?_,?_,?_⟩
  · simp only [eval_add,eval_mul]
    calc _ = (F.eval 1 + G.eval 1)*(H.eval 1 + K.eval 1) := by ring
      _ ≤ _ := Nat.mul_le_mul m m'
  · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le p p') (natDegree_mul_le_of_le q q')
  · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le p q') (natDegree_mul_le_of_le q p')

theorem twice (u : Rep s B n c a x) : Rep s B n (2*c) (2*a) (2*x) := by
  simpa [two_mul] using u.add u

/-- The packed integer determines the real value. -/
theorem unique (u : Rep s B n c a x) (v : Rep s B k d a y) (hc : c + d < B) : x = y := by
  obtain ⟨F,G,e,rfl,m,-⟩ := u; obtain ⟨H,K,e',rfl,m',-⟩ := v
  have q : F+K = H+G := by
    apply RankThree.unique (B := B)
    · rw [eval_add]; omega
    · rw [eval_add]; omega
    · rw [eval_add,eval_add]; omega
  have := congrArg (at_ s) q
  simp only [at_add] at this
  linarith

end Rep

/-- The sum of the bias in the first `f` lanes. -/
def bias (B h : ℕ) : ℕ → ℕ
  | 0 => 0
  | f+1 => h + B * bias B h f

def fold (w h : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, A, n => ((A % 2^w - h) + (h - A % 2^w)) + n * fold w h f (A / 2^w) n

theorem fold_core (hB : 2^w = 2*h) (F G : ℕ[X]) (A : ℕ)
    (hF : ∀ i, f ≤ i → F.coeff i = 0) (hG : ∀ i, f ≤ i → G.coeff i = 0)
    (m : F.eval 1 + G.eval 1 < h)
    (e : (A:ℤ) = ((F.eval (2^w) : ℕ) : ℤ) - (G.eval (2^w) : ℕ) + (bias (2^w) h f : ℕ)) :
    ∃ u, Law s (fold w h f A) u ∧ fold w h f A 1 ≤ F.eval 1 + G.eval 1 ∧
      (0 ≤ s → |at_ s F - at_ s G| ≤ u) := by
  induction f generalizing F G A with
  | zero =>
    have a : F = 0 := by ext i; simpa using hF i (Nat.zero_le _)
    have b : G = 0 := by ext i; simpa using hG i (Nat.zero_le _)
    subst a b
    exact ⟨_,Law.const 0,by simp [fold],by simp⟩
  | succ f ih =>
    have m' := m
    rw [eval_split F 1,eval_split G 1] at m'
    rw [eval_split F,eval_split G,bias] at e
    set u := F.coeff 0; set v := G.coeff 0
    have low : u + v < h := by omega
    obtain ⟨t,ht⟩ : ∃ t : ℕ, t + v = u + h := ⟨u+h-v,by omega⟩
    have tl : t < 2^w := by omega
    have pos : 0 < 2^w := by omega
    have q : ((A:ℤ) - t) = (2^w:ℕ) * (((F.divX.eval (2^w) : ℕ):ℤ) - (G.divX.eval (2^w) : ℕ)
        + (bias (2^w) h f : ℕ)) := by
      have : (t:ℤ) + v = u + h := by exact_mod_cast ht
      rw [e]; push_cast; linear_combination -this
    have div : ((A / 2^w : ℕ):ℤ) = ((F.divX.eval (2^w) : ℕ):ℤ) - (G.divX.eval (2^w) : ℕ)
        + (bias (2^w) h f : ℕ) ∧ A % 2^w = t := by
      set z := ((F.divX.eval (2^w) : ℕ):ℤ) - (G.divX.eval (2^w) : ℕ) + (bias (2^w) h f : ℕ)
      have eA : (A:ℤ) = t + (2^w:ℕ) * z := by linarith
      constructor
      · rw [Int.natCast_div,eA,Int.add_mul_ediv_left _ _ (by exact_mod_cast pos.ne'),
          Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast tl),zero_add]
      · have := congrArg (· % ((2^w:ℕ):ℤ)) eA
        simp only [Int.add_mul_emod_self_left] at this
        rw [Int.emod_eq_of_lt (a := (t:ℤ)) (by positivity) (by exact_mod_cast tl)] at this
        exact_mod_cast this
    obtain ⟨r,law,one,bd⟩ := ih F.divX G.divX (A / 2^w)
      (fun i hi => by rw [coeff_divX]; exact hF _ (by omega))
      (fun i hi => by rw [coeff_divX]; exact hG _ (by omega)) (by omega) div.1
    refine ⟨_,(Law.const ((A % 2^w - h) + (h - A % 2^w))).add (Law.var.mul law),?_,?_⟩
    · rw [fold,div.2,eval_split F 1,eval_split G 1]
      omega
    · intro hs
      rw [at_split F,at_split G,div.2]
      have a : |(u:ℝ)-v| ≤ (((t - h) + (h - t) : ℕ):ℝ) := by
        have tr : (t:ℝ) + v = u + h := by exact_mod_cast ht
        rcases Nat.le_total h t with c | c
        · rw [Nat.sub_eq_zero_of_le c,Nat.add_zero,Nat.cast_sub c]
          have : (h:ℝ) ≤ t := by exact_mod_cast c
          rw [show (u:ℝ)-v = t-h by linarith,abs_of_nonneg (by linarith)]
        · rw [Nat.sub_eq_zero_of_le c,Nat.zero_add,Nat.cast_sub c]
          have : (t:ℝ) ≤ h := by exact_mod_cast c
          rw [show (u:ℝ)-v = -(h-t) by linarith,abs_neg,abs_of_nonneg (by linarith)]
      calc _ = |((u:ℝ)-v) + s*(at_ s F.divX - at_ s G.divX)| := by congr 1; ring
        _ ≤ |(u:ℝ)-v| + s*|at_ s F.divX - at_ s G.divX| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul,abs_of_nonneg hs]
        _ ≤ _ := add_le_add a (mul_le_mul_of_nonneg_left (bd hs) hs)

theorem Rep.fold (hB : 2^w = 2*h) (u : Rep s (2^w) n c a x) (hn : n < f) (hc : c < h)
    (A : ℕ) (e : (A:ℤ) = a + (bias (2^w) h f : ℕ)) :
    ∃ v, Law s (fold w h f A) v ∧ RankThree.fold w h f A 1 ≤ c ∧ (0 ≤ s → |x| ≤ v) := by
  obtain ⟨F,G,rfl,rfl,m,p,q⟩ := u
  obtain ⟨v,l,o,b⟩ := fold_core (s := s) hB F G A
    (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega))
    (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)) (by omega) e
  exact ⟨v,l,o.trans m,b⟩

#print axioms Rep.mul
#print axioms Rep.unique
#print axioms Rep.fold
end Erdos1020.RankThree
