import Erdos1020General.RankCover

/-! Normalize the polygon by the conditional inclusion probability. Both the line error and its monotone part use the first slope. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c g h k l p q s t u v w x y z C M₀ H₀ : ℝ}

def retained (l : ℝ) (P Q : ℝ → ℝ) (w : ℝ) := P w+(1-l)*w*Q w

def income (l v : ℝ) (P Q : ℝ → ℝ) (w : ℝ) :=
  l*(w*P w+(v+(1-l)*w^2)*Q w)

def error (P Q : ℝ → ℝ) (w x : ℝ) := P x-P w+(x-w)*Q w

structure Quote (C H₀ l v r₀ r₁ k cut : ℝ) (P Q : ℝ → ℝ) : Prop where
  pos : 0 ≤ r₀
  cost : 0 ≤ r₁
  origin : P 0 = r₀
  low : ∀ x, 0 ≤ P x
  high : ∀ x, 0 ≤ x → P x ≤ r₀
  cap : ∀ w, 0 ≤ Q w ∧ Q w ≤ r₁
  signs : ∀ w x, x ≤ C+H₀*w → 0 ≤ (w-x)*error P Q w x
  lip : ∀ w x, |error P Q w x| ≤ r₁*|x-w|
  keep : ∀ w, 0 ≤ w → 0 ≤ retained l P Q w ∧ retained l P Q w ≤ r₀ ∧
    r₀-r₁*w ≤ retained l P Q w
  pay : ∀ w, 0 ≤ w → k ≤ income l v P Q w+r₀*max 0 (cut-l*w)

namespace Choice
variable {P L : ℝ → ℝ} (d : Choice C H₀ M₀ g z a k p q) (f : Polygon C H₀ M₀ g z p q P L)
include d f

theorem keep (l0 : 0 < l) (l1 : l ≤ 1) (w0 : 0 ≤ w) :
    0 ≤ P w+(1-l)*w*L (max z w) ∧ P w+(1-l)*w*L (max z w) ≤ p+z*q ∧
      p+z*q-q*w ≤ P w+(1-l)*w*L (max z w) := by
  have n := (f.range w).1
  have t := mul_nonneg (mul_nonneg (sub_nonneg.mpr l1) w0) n
  have h := f.origin d.z1 (d.a0.trans d.az)
  have e := f.below d.z1 w0
  rw [h] at e
  have g := (f.mono 0 w w0).2
  rw [h] at g
  exact ⟨add_nonneg (f.pos _) t,by linarith only [e,mul_nonneg (mul_nonneg l0.le w0) n],
    by linarith only [g,t]⟩

theorem quote (l0 : 0 < l) (l1 : l ≤ 1) (g1 : g ≤ 1-l) (v0 : 0 ≤ v) (vm : v ≤ M₀)
    (e : s ≤ line k 1 (v/M₀)) (t : l*line a z (v/M₀) ≤ u) :
    Quote C H₀ l v ((p+z*q)/l) (q/l) s u (fun x => P x/l) (fun w => L (max z w)/l) := by
  have h := f.origin d.z1 (d.a0.trans d.az)
  have b := add_nonneg f.pn (mul_nonneg (d.a0.trans d.az) f.qn)
  have a1 (w x : ℝ) : error (fun x => P x/l) (fun y => L (max z y)/l) w x =
      (P x-P w+(x-w)*L (max z w))/l := by unfold error; ring
  refine ⟨div_nonneg b l0.le,div_nonneg f.qn l0.le,by rw [h],
    fun x => div_nonneg (f.pos _) l0.le,?_,?_,?_,?_,?_,?_⟩
  · intro x x0
    exact div_le_div_of_nonneg_right ((sub_nonneg.mp (f.mono 0 x x0).1).trans h.le) l0.le
  · exact fun w => ⟨div_nonneg (f.range w).1 l0.le,
      div_le_div_of_nonneg_right (f.range w).2 l0.le⟩
  · intro w x x1
    rw [a1,← mul_div_assoc]
    exact div_nonneg (f.sign d.d.h d.z1 x1) l0.le
  · intro w x
    rw [a1,abs_div,abs_of_pos l0,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (f.lip _ _) l0.le
  · intro w w0
    rw [retained,← mul_div_assoc,← add_div,div_mul_eq_mul_div,← sub_div]
    have a := d.keep f l0 l1 w0
    exact ⟨div_nonneg a.1 l0.le,div_le_div_of_nonneg_right a.2.1 l0.le,
      div_le_div_of_nonneg_right a.2.2 l0.le⟩
  · intro w w0
    have g := d.guarantee f w0 l0.le l1 g1 v0 vm
    rw [income,← mul_div_assoc,← mul_div_assoc,← add_div,mul_div_cancel₀ _ l0.ne']
    apply (e.trans g).trans
    apply add_le_add (le_refl _)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ b
    rw [le_div_iff₀ l0,mul_comm,mul_max_of_nonneg _ _ l0.le,mul_zero]
    exact max_le_max le_rfl (by linarith only [t])

end Choice

end Curve

#print axioms Curve.Choice.quote
end Erdos1020.Slice.Traces.Low
