import Erdos1020General.RankChordGain

/-! A finite polygonal price. The leftmost interval continues back to zero with the first slope. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c d f g h k l p q s t u w x y z C M₀ H₀ : ℝ}

structure Polygon (C H₀ M₀ g a p q : ℝ) (P L : ℝ → ℝ) : Prop where
  pn : 0 ≤ p
  qn : 0 ≤ q
  pos : ∀ x, 0 ≤ P x
  line : ∀ x, x ≤ C+H₀*a → P x = p+(a-x)*q
  slope : L a = q
  bounds : ∀ w, a ≤ w → 0 ≤ L w ∧ L w ≤ q
  mono : ∀ x y, x ≤ y → 0 ≤ P x-P y ∧ P x-P y ≤ (y-x)*q
  lo : ∀ w, a ≤ w → ∀ x, x ≤ w → P w+(w-x)*L w ≤ P x
  hi : ∀ w, a ≤ w → ∀ x, w ≤ x → x ≤ C+H₀*w → P x ≤ P w+(w-x)*L w
  pay : ∀ w, a ≤ w → 1 ≤ amount M₀ g w (P w) (L w)

def Has (C H₀ M₀ g a p q : ℝ) := ∃ P L, Polygon C H₀ M₀ g a p q P L

theorem end_line (u : 0 ≤ p) (e : 1 ≤ a*p) : Has C H₀ M₀ g a p 0 := by
  refine ⟨fun _ => p, fun _ => 0,u,le_rfl,fun _ => u,?_,rfl,?_,?_,?_,?_,?_⟩
  · intro x _; simp
  · exact fun _ _ => ⟨le_rfl,le_rfl⟩
  · intro x y _; simp
  · intro w _ x _; simp
  · intro w _ x _ _; simp
  · intro w h
    simpa [amount] using (e.trans (mul_le_mul_of_nonneg_right h u))

def join (P : ℝ → ℝ) (b p q x : ℝ) := if x ≤ b then p+(b-x)*q else P x

def slope (L : ℝ → ℝ) (a b H₀ q t w : ℝ) :=
  if w ≤ b then blend (b-w) (w-a) H₀ q t else L w

variable {P L : ℝ → ℝ}

namespace Polygon
variable (j : Polygon C H₀ M₀ g b p t P L)
include j

theorem base (e : b ≤ C+H₀*b) : P b = p := by simpa using j.line b e

theorem paid (e : b ≤ C+H₀*b) : 1 ≤ amount M₀ g b p t := by
  simpa only [j.slope,j.base e] using j.pay b le_rfl

theorem right (e : b ≤ C+H₀*b) (u : b ≤ x) : join P b p q x = P x := by
  rcases u.eq_or_lt with rfl|u
  · simp [join,j.base e]
  · exact if_neg u.not_ge

theorem bound (o : t ≤ q) (x : ℝ) : 0 ≤ join P b p q x := by
  unfold join
  split_ifs with h
  · exact add_nonneg j.pn (mul_nonneg (sub_nonneg.mpr h) (j.qn.trans o))
  exact j.pos x

theorem paste (e : b ≤ C+H₀*b) (o : t ≤ q) (u : x ≤ y) :
    0 ≤ join P b p q x-join P b p q y ∧ join P b p q x-join P b p q y ≤ (y-x)*q := by
  rcases le_total b x with l|l
  · rw [j.right e l,j.right e (l.trans u)]
    exact ⟨(j.mono x y u).1,(j.mono x y u).2.trans
      (mul_le_mul_of_nonneg_left o (sub_nonneg.mpr u))⟩
  rw [join,if_pos l]
  rcases le_total y b with v|v
  · rw [join,if_pos v]
    constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr u) (j.qn.trans o)]
  rw [j.right e v]
  have f := j.mono b y v
  rw [j.base e] at f
  constructor
  · linarith only [f.1,mul_nonneg (sub_nonneg.mpr l) (j.qn.trans o)]
  · linarith only [f.2,mul_le_mul_of_nonneg_left o (sub_nonneg.mpr v)]

end Polygon

end Curve

#print axioms Curve.end_line
#print axioms Curve.Polygon.paste
end Erdos1020.Slice.Traces.Low
