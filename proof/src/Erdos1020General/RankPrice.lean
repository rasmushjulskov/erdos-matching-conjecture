import Erdos1020General.RankJoin

/-! Build a price on a finite chain by adjoining intervals, ending in a constant price on the unbounded ray. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c d g h k l p q s t u w x y z C M₀ H₀ : ℝ}

theorem prepend (d : Caps C H₀ M₀ g) (ba : b = C+H₀*a) (an : 0 ≤ a)
    (lt : a < b) (ord : t ≤ q) (e : 1 ≤ amount M₀ g a (p+(b-a)*q) q)
    (tail : Has C H₀ M₀ g b p t) :
    Has C H₀ M₀ g a (p+(b-a)*q) q := by
  obtain ⟨P,L,f⟩ := tail
  have j : Step H₀ C a b q t := ⟨d.h,ba,lt,ord⟩
  have o := f.qn.trans ord
  refine ⟨join P b p q,slope L a b H₀ q t,add_nonneg f.pn (mul_nonneg (sub_nonneg.mpr lt.le) o),
    o,f.bound ord,?_,j.start L,fun _ => j.slopes f,fun _ _ => f.paste j.next ord,
    fun _ u _ h => j.left f u h,fun _ u _ h => j.right f u h,?_⟩
  · intro x l
    rw [join,if_pos (ba ▸ l : x ≤ b)]
    ring
  intro w h
  by_cases v : w ≤ b
  · rw [join,if_pos v,slope,if_pos v]
    exact (j.chord f.qn h v).price d ba an e (f.paid j.next)
  have l := le_of_not_ge v
  rw [f.right j.next l,slope,if_neg v]
  exact f.pay w l

variable {P L : ℝ → ℝ}
namespace Polygon
variable (f : Polygon C H₀ M₀ g a p q P L)
include f

theorem range (w : ℝ) : 0 ≤ L (max a w) ∧ L (max a w) ≤ q :=
  f.bounds _ (le_max_left _ _)

theorem origin (h : a ≤ C+H₀*a) (an : 0 ≤ a) : P 0 = p+a*q := by
  simpa using f.line 0 (an.trans h)

theorem below (h : a ≤ C+H₀*a) (u : x ≤ w) :
    P w+(w-x)*L (max a w) ≤ P x := by
  rcases le_total a w with r|r
  · rw [max_eq_right r]
    exact f.lo w r x u
  rw [max_eq_left r,f.slope,f.line w (r.trans h),f.line x (u.trans (r.trans h))]
  exact le_of_eq (by ring)

theorem above (d : 0 < H₀) (h : a ≤ C+H₀*a) (u : w ≤ x) (v : x ≤ C+H₀*w) :
    P x ≤ P w+(w-x)*L (max a w) := by
  rcases le_total a w with r|r
  · rw [max_eq_right r]
    exact f.hi w r x u v
  have e := v.trans (add_le_add (le_refl C) (mul_le_mul_of_nonneg_left r d.le))
  rw [max_eq_left r,f.slope,f.line w (r.trans h),f.line x e]
  exact le_of_eq (by ring)

theorem lip (w x : ℝ) : |P x-P w+(x-w)*L (max a w)| ≤ q*|x-w| := by
  have r := f.range w
  rw [abs_le]
  rcases le_total w x with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    have t := mul_le_mul_of_nonneg_left r.2 (sub_nonneg.mpr l)
    have v := mul_nonneg (sub_nonneg.mpr l) r.1
    constructor <;> linarith only [t,v,(f.mono w x l).1,(f.mono w x l).2]
  rw [abs_of_nonpos (sub_nonpos.mpr l)]
  have t := mul_le_mul_of_nonneg_left r.2 (sub_nonneg.mpr l)
  have v := mul_nonneg (sub_nonneg.mpr l) r.1
  constructor <;> linarith only [t,v,(f.mono x w l).1,(f.mono x w l).2]

theorem sign (d : 0 < H₀) (h : a ≤ C+H₀*a) (v : x ≤ C+H₀*w) :
    0 ≤ (w-x)*(P x-P w+(x-w)*L (max a w)) := by
  rcases le_total x w with l|l
  · exact mul_nonneg (sub_nonneg.mpr l) (by linarith only [f.below h l])
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (by linarith only [f.above d h l v])

end Polygon

end Curve

#print axioms Curve.prepend
#print axioms Curve.Polygon.sign
#print axioms Curve.Polygon.lip
end Erdos1020.Slice.Traces.Low
