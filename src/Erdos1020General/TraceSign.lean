import Erdos1020General.TraceBudget

/-! A single comparison at w=q covers both small-density exclusions.
Completing a square removes any monotonicity check in the mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n m t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {a b d c j q u z l x y w p h : ℝ}

def Signs (a d u c j q : ℝ) :=
  let s := a-d*q*c
  0 < s ∧ u*(j-q*c^2) < s^2 ∧ u*c ≤ d*s

theorem positive_cost (r : Signs a d u c j q) (u0 : 0 ≤ u) (d0 : 0 ≤ d)
    (w0 : 0 < w) (c0 : 0 ≤ c) (small : w ≤ q) (h : x ≤ c*w) (limit : a ≤ b) :
    d*x ≤ b ∧ u*(j*w-x^2) < w*(b-d*x)^2 := by
  let s := a-d*q*c
  have t : 0 ≤ q*c-x := sub_nonneg.mpr (h.trans
    ((mul_le_mul_of_nonneg_left small c0).trans_eq (mul_comm _ _)))
  have dt := mul_nonneg d0 t
  change 0 < s ∧ u*(j-q*c^2) < s^2 ∧ u*c ≤ d*s at r
  have bot : s+d*(q*c-x) ≤ b-d*x := by unfold s; linarith only [limit]
  have pos := add_nonneg r.1.le dt
  refine ⟨sub_nonneg.mp (pos.trans bot),?_⟩
  have rise : s^2+2*s*(d*(q*c-x)) ≤ (b-d*x)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ pos bot 2)
    linarith only [sq_nonneg (d*(q*c-x))]
  have main := mul_lt_mul_of_pos_left r.2.1 w0
  have slope := mul_le_mul_of_nonneg_left r.2.2 (mul_nonneg w0.le t)
  have tail := mul_nonneg u0 (add_nonneg (sq_nonneg (x-w*c))
    (mul_nonneg (mul_nonneg w0.le (sq_nonneg c)) (sub_nonneg.mpr small)))
  linarith only [main,slope,tail,mul_le_mul_of_nonneg_left rise w0.le]

theorem single_test (sg : Signs (m*z) (drift m) (allowance m^2*a) c j q)
    (s : Swing m b p x y) (p0 : 0 ≤ p) (w0 : 0 < w) (a1 : 1 ≤ a)
    (cost : w ≤ a*p) (c0 : 0 ≤ c) (first : x ≤ c*w) (second : y ≤ j*w)
    (lb : z ≤ b) : q < w := by
  by_contra! h
  have a0 : 0 ≤ a := by linarith
  have e := positive_cost sg (by positivity) (by unfold drift; exact add_nonneg (Nat.cast_nonneg _) (damp_pos _).le) w0 c0 h first
    (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg _))
  have top := mul_le_mul_of_nonneg_left (s.zero p0 e.1) a0
  have bottom := mul_le_mul_of_nonneg_right cost (sq_nonneg ((m:ℝ)*b-drift m*x))
  have last := mul_le_mul_of_nonneg_left second (mul_nonneg (sq_nonneg (allowance m)) a0)
  linarith only [top,bottom,last,e.2]

theorem Frame.small_sign (p : Frame m (t+1) M T) (o : OnLine (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T)
    (sg : Signs (m*z) (drift m) (allowance m^2*a) c j q)
    (a1 : 1 ≤ a) (cost : 1-lowerFail (m+1) (t+1) ≤ a*upWeight m t)
    (c0 : 0 ≤ c) (h1 : Tier m t 1 c) (j0 : 0 ≤ j) (h2 : Tier m t 2 j)
    (lb : z ≤ lowWeight m t) (hp : a*l ≤ q) (hw : h ≤ q) :
    l < density m t T G H ∧ h < mass m (t+1) G H T := by
  have s := p.swing o.toPair ls hit
  have w := p.to_density o.toPair a1 cost
  have g := single_test sg s (p.density_pos o.toPair hit).le (p.mass_pos o.toPair hit)
    a1 w c0 (p.budget_bound o (.inl rfl) c0 h1) (p.budget_bound o (.inr rfl) j0 h2) lb
  exact ⟨lt_of_mul_lt_mul_left (hp.trans_lt (g.trans_le w)) (by linarith),hw.trans_lt g⟩

#print axioms positive_cost
#print axioms Frame.small_sign
end Erdos1020.Slice.Traces
