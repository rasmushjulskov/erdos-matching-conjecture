import Erdos1020General.LinkPriceProfitForm
import Erdos1020General.LinkPriceCommon

/-! The two full-interval price tests and the profit test split
at 9/20. Both sides include the common endpoint. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice.Homogeneous
open Traces.Pencil.Calc Traces.Outer.Test
open scoped Arithmetic
variable {z : Axis Wire} {u : Tariff Wire} {d : Burden Wire} {c : LineData Wire} {t : ℝ}

def low : Expr := const (9/20)*point
def high : Expr := const (9/20)*(unit-point)+point

theorem halves {P : ℝ} (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (P = low.val t ∨ P = high.val t) := by
  rcases le_total P (9/20) with w|w
  · obtain ⟨t,l,h,e⟩ := between_points p₀ w
    refine ⟨t,l,h,Or.inl ?_⟩
    change P = 9/20*t
    linarith only [e]
  obtain ⟨t,l,h,e⟩ := between_points w p₁
  refine ⟨t,l,h,Or.inr ?_⟩
  change P = 9/20*(1-t)+t
  linarith only [e]

def checkSigns (z : Axis Wire) (c : LineData Wire) (u : Tariff Wire) (d : Burden Wire) : Bool :=
  (slopeTest z u d point).code.good && (shiftTest z u point).code.good &&
    (profitTest z c u d low).code.good && (profitTest z c u d high).code.good

theorem signs {P : ℝ} (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (g : checkSigns z c u d = true) :
    tests z.read c.read u.read d.read P := by
  simp only [checkSigns,Bool.and_eq_true] at g
  obtain ⟨⟨⟨a,b⟩,s⟩,v⟩ := g
  refine ⟨slope_ok (p := point) p₀ p₁ a,shift_ok (p := point) p₀ p₁ b,?_⟩
  obtain ⟨t,l,h,e|e⟩ := halves p₀ p₁
  · rw [e]; exact profit_ok (p := low) l h s
  rw [e]; exact profit_ok (p := high) l h v

end Erdos1020.Slice.LinkPrice.Homogeneous

namespace Erdos1020.Slice.LinkPrice.Saved
open Traces.Outer.Test Homogeneous

def priced (s : Baseline) (u : Tariff Wire) (d : Burden Wire) : Bool :=
  (checkTariff s.z s.b u).code && (checkBurden s.z s.c u d).code &&
    checkSigns s.z s.c u d

theorem close {s : Baseline} {u : Tariff Wire} {d : Burden Wire}
    (h : priced s u d = true) : Closed s := by
  intro n m r M T G H a P _ v w
  simp only [priced,Bool.and_eq_true] at h
  have t := GoodTariff.sound s.z s.b u ((checkTariff s.z s.b u).sound h.1.1)
  have f := GoodBurden.sound s.z s.c u d ((checkBurden s.z s.c u d).sound h.1.2)
  have p : Priced m r M T G H a s.z.read s.b.read s.c.read P u.read d.read :=
    ⟨w,t,f,v.le⟩
  exact p.impossible (profitable t w.p0 w.p1 (signs w.p0 w.p1 h.2))

#print axioms Homogeneous.signs
#print axioms close
end Erdos1020.Slice.LinkPrice.Saved
