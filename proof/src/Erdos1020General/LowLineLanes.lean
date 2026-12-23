import Erdos1020General.RankThreePoly

/-! Integer polynomials evaluated at one large base. A natural number whose
lanes are all small has nonnegative coefficients, and one bit mask tests every
lane at once. All tests of the low lines reduce to `Val.nonneg`. -/

namespace Erdos1020.LowLine
open Polynomial RankThree

variable {s x y : ℝ} {B c d n k w l : ℕ} {a b : ℤ}

/-- `a` is the value at `B` of an integer polynomial with coefficient sum at
most `c`, and `x` is its value at `s`. -/
def Val (s : ℝ) (B c : ℕ) (a : ℤ) (x : ℝ) : Prop :=
  ∃ F G : ℕ[X], a = ((F.eval B : ℕ) : ℤ) - (G.eval B : ℕ) ∧ x = at_ s F - at_ s G ∧
    F.eval 1 + G.eval 1 ≤ c

namespace Val

theorem nat (n : ℕ) : Val s B n n n := ⟨C n,0,by simp,by simp,by simp⟩
theorem var : Val s B 1 B s := ⟨X,0,by simp,by simp,by simp⟩

theorem weaken (u : Val s B c a x) (h : c ≤ d) : Val s B d a x := by
  obtain ⟨F,G,e,v,m⟩ := u
  exact ⟨F,G,e,v,m.trans h⟩

theorem add (u : Val s B c a x) (v : Val s B d b y) : Val s B (c+d) (a+b) (x+y) := by
  obtain ⟨F,G,rfl,rfl,m⟩ := u; obtain ⟨H,K,rfl,rfl,m'⟩ := v
  exact ⟨F+H,G+K,by simp only [eval_add]; push_cast; ring,by simp only [at_add]; ring,
    by simp only [eval_add]; omega⟩

theorem neg (u : Val s B c a x) : Val s B c (-a) (-x) := by
  obtain ⟨F,G,rfl,rfl,m⟩ := u
  exact ⟨G,F,by ring,by ring,by omega⟩

theorem sub (u : Val s B c a x) (v : Val s B d b y) : Val s B (c+d) (a-b) (x-y) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem mul (u : Val s B c a x) (v : Val s B d b y) : Val s B (c*d) (a*b) (x*y) := by
  obtain ⟨F,G,rfl,rfl,m⟩ := u; obtain ⟨H,K,rfl,rfl,m'⟩ := v
  refine ⟨F*H+G*K,F*K+G*H,by simp only [eval_add,eval_mul]; push_cast; ring,
    by simp only [at_add,at_mul]; ring,?_⟩
  simp only [eval_add,eval_mul]
  calc _ = (F.eval 1 + G.eval 1)*(H.eval 1 + K.eval 1) := by ring
    _ ≤ _ := Nat.mul_le_mul m m'

theorem pow (u : Val s B c a x) (k : ℕ) : Val s B (c^k) (a^k) (x^k) := by
  induction k with
  | zero => simpa using nat (s := s) (B := B) 1
  | succ k ih => simpa only [pow_succ] using ih.mul u

/-- The integer determines the real value. -/
theorem unique (u : Val s B c a x) (v : Val s B d a y) (h : c+d < B) : x = y := by
  obtain ⟨F,G,e,rfl,m⟩ := u; obtain ⟨H,K,e',rfl,m'⟩ := v
  have q : F+K = H+G := by
    apply RankThree.unique (B := B)
    · rw [eval_add]; omega
    · rw [eval_add]; omega
    · rw [eval_add,eval_add]; omega
  have := congrArg (at_ s) q
  simp only [at_add] at this
  linarith

end Val

theorem spread_base (w : ℕ) : ∀ l a, a < 2^(w*l) → spread w l a (2^w) = a
  | 0,a,h => by simp only [Nat.mul_zero,pow_zero,Nat.lt_one_iff] at h; simp [spread,h]
  | l+1,a,h => by
    have q : a/2^w < 2^(w*l) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w),← pow_add]
      simpa [Nat.mul_succ] using h
    rw [spread,spread_base w l _ q]
    exact Nat.mod_add_div a (2^w)

/-- A word with `l` lanes is a polynomial at its own base. -/
theorem word (s : ℝ) (h : c < 2^(w*l)) : Val s (2^w) (spread w l c 1) c (real s w l c) := by
  obtain ⟨F,e,q⟩ := real_law s w l c
  refine ⟨F,0,?_,by simp [q],by simp [e]⟩
  have := spread_base w l c h
  rw [e] at this
  simp [this]

theorem real_nonneg (h : 0 ≤ s) (w l c : ℕ) : 0 ≤ real s w l c := (real_law s w l c).nonneg h

/-- The bits from `k` to `w-1` of each of `l` lanes. -/
def mask (w k : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => (2^w-2^k) + 2^w*mask w k l

theorem small_lane {r : ℕ} (h : k ≤ w) (lt : r < 2^w) (e : r &&& (2^w-2^k) = 0) : r < 2^k := by
  have m : 2^w-2^k = (2^(w-k)-1)*2^k := by
    rw [Nat.sub_mul,one_mul,← pow_add,Nat.sub_add_cancel h]
  have q : r/2^k &&& (2^(w-k)-1) = 0 := by
    have := congrArg (· / 2^k) e
    simp only [Nat.zero_div] at this
    rwa [Nat.and_div_two_pow,m,Nat.mul_div_cancel _ (Nat.two_pow_pos k)] at this
  have t : r/2^k < 2^(w-k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),← pow_add,Nat.sub_add_cancel h]
    exact lt
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt t] at q
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp q

/-- One mask bounds the sum of all lanes. -/
theorem lanes_sum (h : k ≤ w) : ∀ l a, a &&& mask w k l = 0 → spread w l a 1 ≤ l*2^k
  | 0,_,_ => by simp [spread]
  | l+1,a,e => by
    have c : 2^w-2^k < 2^w := Nat.sub_lt (Nat.two_pow_pos w) (Nat.two_pow_pos k)
    have low : a%2^w &&& (2^w-2^k) = 0 := by
      have := congrArg (· % 2^w) e
      simpa only [Nat.and_mod_two_pow,mask,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c,
        Nat.zero_mod] using this
    have high : a/2^w &&& mask w k l = 0 := by
      have := congrArg (· / 2^w) e
      simpa only [Nat.and_div_two_pow,mask,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt c,Nat.zero_add,Nat.zero_div] using this
    have a0 := small_lane h (Nat.mod_lt a (Nat.two_pow_pos w)) low
    have a1 := lanes_sum h l _ high
    rw [spread,Nat.one_mul,Nat.succ_mul]
    omega

/-- A natural number with small lanes has a nonnegative value. -/
theorem Val.nonneg {t : ℕ} (hs : 0 ≤ s) (v : Val s (2^w) c t x) (hk : k ≤ w)
    (lt : t < 2^(w*l)) (m : t &&& mask w k l = 0) (room : c+l*2^k < 2^w) : 0 ≤ x := by
  have q := v.unique (word s lt) (lt_of_le_of_lt (Nat.add_le_add_left (lanes_sum hk l t m) c) room)
  exact q ▸ real_nonneg hs w l t

#print axioms word
#print axioms lanes_sum
#print axioms Val.nonneg
end Erdos1020.LowLine
