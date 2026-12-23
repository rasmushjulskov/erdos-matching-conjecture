import Erdos1020General.RankPolygon

/-! The inserted line has the required two-sided sign on every admissible insertion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c d g h k l p q s t u w x y z C M₀ H₀ : ℝ}

structure Step (H₀ C a b q t : ℝ) : Prop where
  h : 0 < H₀
  eq : b = C+H₀*a
  lt : a < b
  ord : t ≤ q

namespace Step
variable (j : Step H₀ C a b q t)
include j

theorem next : b ≤ C+H₀*b := by linarith only [j.eq,mul_le_mul_of_nonneg_left j.lt.le j.h.le]

theorem chord (p : 0 ≤ t) (u : a ≤ w) (v : w ≤ b) : Chord H₀ a b w q t :=
  ⟨j.h,j.lt,u,v,p,j.ord⟩

theorem start (L : ℝ → ℝ) : slope L a b H₀ q t a = q := by
  rw [slope,if_pos j.lt.le,blend,sub_self,mul_zero,zero_mul,add_zero,add_zero]
  have := sub_pos.mpr j.lt
  field_simp

variable {P L : ℝ → ℝ} (f : Polygon C H₀ M₀ g b p t P L)
include f

theorem slopes (u : a ≤ w) : 0 ≤ slope L a b H₀ q t w ∧ slope L a b H₀ q t w ≤ q := by
  rw [slope]
  split_ifs with v
  · have l := (j.chord f.qn u v).bound
    exact ⟨f.qn.trans l.1,l.2⟩
  have l := f.bounds w (le_of_not_ge v)
  exact ⟨l.1,l.2.trans j.ord⟩

theorem left (u : a ≤ w) (h : x ≤ w) :
    join P b p q w+(w-x)*slope L a b H₀ q t w ≤ join P b p q x := by
  by_cases v : w ≤ b
  · have l := (j.slopes f u).2
    rw [join,if_pos v,join,if_pos (h.trans v)]
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h)]
  have l := le_of_not_ge v
  rw [f.right j.next l,slope,if_neg v]
  rcases le_total b x with r|r
  · rw [f.right j.next r]
    exact f.lo w l x h
  have s := f.lo w l b l
  rw [f.base j.next] at s
  rw [join,if_pos r]
  linarith only [s,mul_le_mul_of_nonneg_left ((f.bounds w l).2.trans j.ord) (sub_nonneg.mpr r)]

theorem right (u : a ≤ w) (h : w ≤ x) (e : x ≤ C+H₀*w) :
    join P b p q x ≤ join P b p q w+(w-x)*slope L a b H₀ q t w := by
  by_cases v : w ≤ b
  · have k := j.chord f.qn u v
    rw [slope,if_pos v]
    rcases le_total x b with r|r
    · rw [join,if_pos r,join,if_pos v]
      linarith only [mul_le_mul_of_nonneg_left k.bound.2 (sub_nonneg.mpr h)]
    have w0 : x ≤ C+H₀*b := e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left v j.h.le))
    rw [f.right j.next r,f.line x w0,join,if_pos v]
    have s : 0 ≤ H₀*(w-a)-(x-b) := by linarith only [j.eq,e]
    linarith only [k.eval,mul_nonneg s (sub_nonneg.mpr k.bound.1)]
  have l := le_of_not_ge v
  rw [f.right j.next (l.trans h),f.right j.next l,slope,if_neg v]
  exact f.hi w l x h e

end Step

end Curve

#print axioms Curve.Step.left
#print axioms Curve.Step.right
end Erdos1020.Slice.Traces.Low
