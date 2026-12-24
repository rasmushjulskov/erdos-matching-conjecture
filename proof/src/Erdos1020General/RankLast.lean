import Erdos1020General.RankCap

/-! Use the off-label test already present in the far-region proof, with coefficients that remove the through section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

def liftDiff (m r : ℕ) (i : Fin n) (G : Family n) (H : Row n → ℝ) :=
  primed m r i G H (1-lowWeight m r*remR r) (-(lowWeight m r*remR r))

def unit (m r : ℕ) := gap m r/lowWeight (m+1) r

def signal (m r : ℕ) (i : Fin n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  unit m r * liftDiff m r i G H X

def estimate (m r : ℕ) (i : Fin n) (G : Family n) (H : Row n → ℝ) :=
  K r (ground i) (signal m r i G H)

def average (m r : ℕ) (e h p : ℝ) :=
  normF m r/lowWeight (m+1) r *
    (upWeight m r*e+remR r*(lowWeight m r*normF m r-xParam m)*(h-p))

def signalCap (n m r : ℕ) := (1+rate n r)/lowWeight (m+1) r

theorem mix_range {A B R₀ u g l h v : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (t : A+B=1) (p : 0 ≤ u) (z : 0 ≤ R₀) (w : R₀ ≤ 1) (q : Nested4 g l h v) :
    0 ≤ mix4 A (A*(1+u)) (1-(1-B*R₀)) (1-(1-B*R₀)+-(B*R₀)) g l h v ∧
    mix4 A (A*(1+u)) (1-(1-B*R₀)) (1-(1-B*R₀)+-(B*R₀)) g l h v ≤ 1+u := by
  obtain ⟨v0,vh,hl,lg,g1⟩ := q
  rw [sub_sub_cancel,add_neg_cancel,mix4,zero_mul,add_zero]
  have x : B*R₀ ≤ 1+u := by linarith only [mul_le_of_le_one_right b w,t,a,p]
  have y : A*(1+u) ≤ 1+u := mul_le_of_le_one_left (by positivity) (by linarith only [b,t])
  have u1 : A ≤ 1+u := by linarith only [b,p,t]
  have e := sub_nonneg.mpr vh
  have j := sub_nonneg.mpr hl
  have k := sub_nonneg.mpr lg
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right x e,mul_le_mul_of_nonneg_right y j,
    mul_le_mul_of_nonneg_right u1 k,mul_le_of_le_one_right (by positivity : 0 ≤ 1+u) g1,
    mul_nonneg (by positivity : 0 ≤ 1+u) v0]

theorem unit_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < unit m r :=
  div_pos (gap_positive hm hr) (low_pos (by omega) (by omega))

theorem signal_range (hm : 2 ≤ m) (hr : 3 ≤ r) (ha : Final i) (p : Pair (m+1) r G H)
    (hx : X ∈ layer r (ground i)) :
    0 ≤ signal m r i G H X ∧ signal m r i G H X ≤ signalCap n m r := by
  have u := up_nonneg hm (by omega : 2 ≤ r)
  have b := low_pos hm (by omega : 2 ≤ r)
  have w : remR r ≤ 1 := by rw [remR,R_eq hr];exact sub_le_self _ (by positivity)
  have e := mix_range u b.le (by rw [upWeight]; ring) (show 0 ≤ rate n r by unfold rate; positivity)
    (by unfold remR Ordered.Sections.R; positivity) w (conditional_chain ha (by omega) p hx)
  rw [signal,liftDiff,primed_mix]
  refine ⟨mul_nonneg (unit_pos hm hr).le e.1,
    (mul_le_mul_of_nonneg_left e.2 (unit_pos hm hr).le).trans ?_⟩
  rw [unit,div_mul_eq_mul_div,signalCap]
  apply div_le_div_of_nonneg_right _ (low_pos (by omega) (by omega)).le
  exact mul_le_of_le_one_left (by unfold rate;positivity) (sub_le_self _ (by positivity))

theorem average_eq {x R₀ d t A B b g h p : ℝ} (e : A+B=1) (s : d=1-x*(1-R₀))
    (q : d*t=x) :
    let N := 1+x*R₀
    d/b * center A t g (N*h-x*R₀*p) p (1-B*R₀) (-(B*R₀)) =
      N/b * (A*(g-h)+R₀*(B*N-x)*(h-p)) := by
  have a : A = 1-B := by linarith
  rw [a]
  dsimp only [center]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  have z : d*(1+t) = 1+x*R₀ := by linarith only [q,s]
  linear_combination (1-B)*(g-((1+x*R₀)*h-x*R₀*p))*z +
    (B*R₀*((1+x*R₀)*h-x*R₀*p-p))*s

#print axioms signal_range
#print axioms average_eq
end Erdos1020.Slice.Traces.Low
