import Erdos1020General.NodeTerms

/-! Signed divided differences by adjacent reciprocal subtraction. Equal nodes are allowed throughout. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem subtract (i : ℕ) (hx : p.Safe x) (hy : p.Safe y) (xs : List ℝ) :
    (y-x)*p.term i (x::y::xs) = p.term i (x::xs) - p.term i (y::xs) := by
  induction i with
  | zero =>
    apply mul_left_cancel₀ (show x+p.a ≠ 0 from hx.ne')
    have f := congrArg ((y-x) * ·) (p.first hx (y::xs))
    linarith only [f,p.first hx xs,p.first hy xs]
  | succ i ih =>
    apply mul_left_cancel₀ (hx.den (i+1)).ne'
    have f := congrArg ((y-x) * ·) (p.rec_step i hx (y::xs))
    linarith only [f,p.rec_step i hx xs,p.rec_step i hy xs,congrArg (p.step i * ·) ih]

theorem swap (i : ℕ) (hx : p.Safe x) (hy : p.Safe y) (xs : List ℝ) :
    p.term i (x::y::xs) = p.term i (y::x::xs) := by
  by_cases e : y = x
  · rw [e]
  apply mul_left_cancel₀ (sub_ne_zero.mpr e)
  linarith only [p.subtract i hx hy xs,p.subtract i hy hx xs]

theorem term_perm (i : ℕ) (m : xs.Perm ys) (h : p.Good xs) :
    p.term i xs = p.term i ys := by
  induction m generalizing i with
  | nil => rfl
  | cons x m ih =>
    rw [cons] at h
    induction i with
    | zero => rw [term_zero,term_zero,ih _ h.2]
    | succ i t =>
      rw [term_step,term_step,t,ih _ h.2]
  | swap x y xs =>
    rw [cons,cons] at h
    exact p.swap _ h.1 h.2.1 _
  | trans m n a b =>
    exact (a i h).trans (b i (fun x hx => h _ (m.mem_iff.mpr hx)))

theorem perm (n : ℕ) (m : xs.Perm ys) (h : p.Good xs) : p.dd n xs = p.dd n ys :=
  sum_congr rfl fun i _ => p.term_perm i m h

theorem diff_dd (n : ℕ) (hx : p.Safe x) (hy : p.Safe y) (xs : List ℝ) :
    (y-x)*p.dd n (x::y::xs) = p.dd n (x::xs)-p.dd n (y::xs) := by
  rw [dd,dd,dd,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => p.subtract _ hx hy xs

theorem phi_le (n : ℕ) (hx : p.Safe x) (h : x ≤ y) : p.phi n y ≤ p.phi n x := by
  have t := p.diff_dd n hx (hx.mono h) []
  apply sub_nonneg.mp
  rw [phi,phi,← t]
  exact mul_nonneg (sub_nonneg.mpr h) (p.dd_pos n (by simp [hx,hx.mono h])).le

end Data

#print axioms Data.term_perm
#print axioms Data.diff_dd
#print axioms Data.phi_le
end Erdos1020.Slice.Traces.Peak.Nodes
