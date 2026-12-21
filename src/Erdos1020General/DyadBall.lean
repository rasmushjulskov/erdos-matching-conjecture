import Erdos1020General.DyadRound

/-! Sound addition, multiplication, powers and rational constants for uniform enclosures. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

variable {g : Grid}

def Contains (t : Site g) (a : Ball) (x : ℝ) :=
  a.ok = true → ∃ p, Rep t g.order a.data p ∧ |(unit:ℝ)*x-p| ≤ a.err

variable {t : Site g} {a b : Ball}

namespace Contains

theorem reject (t : Site g) (x : ℝ) : Contains t Ball.reject x := by simp [Contains,Ball.reject]

theorem literal (t : Site g) (n : ℕ) : Contains t (Ball.literal n) n := by
  intro _
  refine ⟨_,Rep.scalar t ((n:ℤ) <<< precision) _,?_⟩
  simp [Ball.literal,Int.shiftLeft_eq',unit,mul_comm]

theorem raw (t : Site g) (z : ℤ) (h : degree g.step i ≤ g.order) :
    Contains t (Ball.raw i z) ((z:ℝ) * t.mon i / unit) := by
  intro _
  refine ⟨_,Rep.atom t z h,?_⟩
  rw [mul_div_cancel₀ _ unit_pos.ne',sub_self,abs_zero]
  positivity

theorem fraction (t : Site g) (n : ℤ) (d : ℕ) :
    Contains t (Ball.fraction n d) ((n:ℝ)/d) := by
  unfold Ball.fraction
  split
  · exact reject _ _
  rename_i h
  have hd : 0 < (d:ℤ) := by omega
  have hd' : 0 < (d:ℝ) := by positivity
  let k := n <<< precision
  let q := k / (d : ℤ)
  intro _
  refine ⟨_,Rep.scalar t q _,?_⟩
  have idn : (unit:ℝ) * ((n:ℝ)/d) - q = ((k - q*d : ℤ) : ℝ) / d := by
    simp only [k,Int.shiftLeft_eq',unit]
    push_cast
    field_simp
  rw [idn,abs_div,abs_of_pos hd']
  change _ ≤ ((if k = q*d then 0 else 1 : ℕ):ℝ)
  split
  · rename_i e; rw [e]; simp
  have m : k - q*d = k % (d:ℤ) := by
    rw [Int.emod_def,mul_comm _ (k/(d:ℤ))]
  rw [m,abs_of_nonneg (by exact_mod_cast Int.emod_nonneg k hd.ne'),Nat.cast_one]
  exact (div_le_one hd').mpr (by exact_mod_cast (Int.emod_lt_of_pos k hd).le)

theorem add (h : Contains t a x) (q : Contains t b y) : Contains t (a.add b) (x+y) := by
  intro ok
  have e := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,hp,u⟩ := h e.1
  obtain ⟨v,hv,w⟩ := q e.2
  refine ⟨_,hp.add hv,?_⟩
  change _ ≤ ((a.err+b.err:ℕ):ℝ)
  rw [Nat.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add u w)

theorem neg (h : Contains t a x) : Contains t a.neg (-x) := by
  intro ok
  obtain ⟨p,hp,u⟩ := h ok
  refine ⟨_,hp.neg,?_⟩
  rw [mul_neg,neg_sub_neg,abs_sub_comm]
  exact u

theorem sub (h : Contains t a x) (q : Contains t b y) : Contains t (a.sub b) (x-y) :=
  h.add q.neg

theorem times (h : Contains t a x) (z : ℤ) : Contains t (a.times z) (x*z) := by
  intro ok
  obtain ⟨p,hp,u⟩ := h ok
  refine ⟨_,hp.times z,?_⟩
  change _ ≤ ((a.err*z.natAbs:ℕ):ℝ)
  rw [Nat.cast_mul,← mul_assoc,← sub_mul,abs_mul,cast_abs z]
  exact mul_le_mul_of_nonneg_right u (by positivity)

theorem widen (h : Contains t a x) (n : ℕ) (e : |(unit:ℝ)*(y-x)| ≤ n) :
    Contains t (a.widen n) y := by
  intro ok
  obtain ⟨p,hp,u⟩ := h ok
  refine ⟨_,hp,?_⟩
  change _ ≤ ((a.err+n:ℕ):ℝ)
  rw [Nat.cast_add,show (unit:ℝ)*y-p=unit*x-p+unit*(y-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add u e)

theorem product (h : Contains t a x) (q : Contains t b y) :
    Contains t (Ball.product g a b) (x*y) := by
  unfold Ball.product
  dsimp only
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨p,hp,u⟩ := h ok.1.1
    obtain ⟨v,hv,w⟩ := q ok.1.2
    have eq := (hp.product hv t.room).read ok.2
    intro _
    refine ⟨_,Rep.of_digits (cut_fits g _) t,product_estimate u w hp.bound hv.bound ?_⟩
    rw [← eq]
    exact cut_err _ _
  exact reject _ _

theorem pow (h : Contains t a x) (i : ℕ) : Contains t (Ball.pow g a i) (x^i) := by
  induction i with
  | zero => rw [pow_zero,Ball.pow]; simpa using literal t 1
  | succ i ih => rw [pow_succ,Ball.pow]; exact ih.product h

end Contains

#print axioms Contains.raw
#print axioms Contains.fraction
#print axioms Contains.add
#print axioms Contains.times
#print axioms Contains.product
#print axioms Contains.pow
end Erdos1020.Dyad
