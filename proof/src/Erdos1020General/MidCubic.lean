import Erdos1020General.MidScalar

/-! Along one interval of the lower singleton probability both tests are cubic.
Four numbers decide their sign. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments

variable {q : Quota ℝ} {P0 P1 g0 g1 θ x h s : ℝ} {c : Strip ℝ}

def line (a b h : ℝ) := a+(b-a)*h

theorem line_ge {a b l : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u : l ≤ a) (v : l ≤ b) : l ≤ line a b h := by
  unfold line
  linarith only [mul_nonneg h0 (sub_nonneg.mpr v),mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr u)]

theorem line_le {a b l : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u : a ≤ l) (v : b ≤ l) : line a b h ≤ l := by
  unfold line
  linarith only [mul_nonneg h0 (sub_nonneg.mpr v),mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr u)]

theorem line_pos {a b : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u : 0 < a) (v : 0 < b) : 0 < line a b h :=
  (lt_min u v).trans_le (line_ge h0 h1 (min_le_left _ _) (min_le_right _ _))

/-- Positivity of the four Bernstein coefficients, from the values at thirds. -/
def Bern (e : ℝ → ℝ) :=
  0 < e 0 ∧ 0 < e 1 ∧ 0 < 18*e (1/3)-9*e (2/3)-5*e 0+2*e 1 ∧
    0 < 18*e (2/3)-9*e (1/3)-5*e 1+2*e 0

def Cubic (e : ℝ → ℝ) := ∀ h, e h = (1-h)^3*e 0+
  (1-h)^2*h*((18*e (1/3)-9*e (2/3)-5*e 0+2*e 1)/2)+
  (1-h)*h^2*((18*e (2/3)-9*e (1/3)-5*e 1+2*e 0)/2)+h^3*e 1

theorem bern_pos {e : ℝ → ℝ} (k : Cubic e) (b : Bern e) (h0 : 0 ≤ h) (h1 : h ≤ 1) : 0 < e h := by
  obtain ⟨a,d,i,j⟩ := b
  have u := sub_nonneg.mpr h1
  rw [k h]
  rcases h0.eq_or_lt with t|t
  · subst t
    simpa using a
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (pow_pos t 3) d)

def lowAt (q : Quota ℝ) (P0 P1 g0 g1 x : ℝ) (c : Strip ℝ) (h : ℝ) :=
  low q (line P0 P1 h) (line g0 g1 h) (q.slope (line g0 g1 h) x) c
def highAt (q : Quota ℝ) (P0 P1 g0 g1 θ x : ℝ) (c : Strip ℝ) (h : ℝ) :=
  high q (line P0 P1 h) (line g0 g1 h) θ (q.slope (line g0 g1 h) x) c

set_option maxHeartbeats 4000000 in
theorem low_cubic : Cubic (lowAt q P0 P1 g0 g1 x c) := by
  intro h
  simp only [lowAt,low,rowH,rowN,head,line,Quota.slope,div_eq_mul_inv]
  ring

set_option maxHeartbeats 4000000 in
theorem row_cubic : Cubic (fun h => rowM q (line P0 P1 h) (line g0 g1 h) θ
    (q.slope (line g0 g1 h) x) c) := by
  intro h
  simp only [rowM,head,line,Quota.slope,div_eq_mul_inv]
  ring

theorem high_cubic : Cubic (highAt q P0 P1 g0 g1 θ x c) := by
  intro h
  have a := low_cubic (q := q) (P0 := P0) (P1 := P1) (g0 := g0) (g1 := g1) (x := x) (c := c) h
  have b := row_cubic (q := q) (P0 := P0) (P1 := P1) (g0 := g0) (g1 := g1) (θ := θ) (x := x) (c := c) h
  simp only [lowAt] at a
  simp only [highAt,high]
  linear_combination a+q.cap*b

/-- Both tests are affine in the ratio when the ramp is replaced by its chord. -/
theorem mix_low (P g v0 v1 : ℝ) :
    low q P g (line v0 v1 s) c = line (low q P g v0 c) (low q P g v1 c) s := by
  unfold low rowH line
  ring

theorem mix_high (P g t0 t1 v0 v1 : ℝ) :
    high q P g (line t0 t1 s) (line v0 v1 s) c =
      line (high q P g t0 v0 c) (high q P g t1 v1 c) s := by
  unfold high low rowH rowM line
  ring

#print axioms bern_pos
#print axioms low_cubic
#print axioms high_cubic
#print axioms mix_high
end Erdos1020.Slice.Traces.Outer.Test.Mid
