import Erdos1020General.LinkPriceRateBounds

/-! Assemble the same five-step polygon at each fraction P. The price
is normalized by its actual value at the translated origin. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}
variable {c : LineData ℝ} {P : ℝ}
variable {u : Tariff ℝ}

def Tariff.steps (u : Tariff ℝ) (z : Axis ℝ) (P : ℝ) :=
  knots u.C u.H u.M (1-z.L) 5 (u.knot z P)

def Tariff.numerator (u : Tariff ℝ) (z : Axis ℝ) (P : ℝ) :=
  (u.steps z P).p+(u.knot z P-u.q P)*(u.steps z P).s

structure Matches (z : Axis ℝ) (u : Tariff ℝ) (P : ℝ) (o : Offer m r) : Prop where
  q : o.q = u.q P
  zed : o.z = u.floor P
  a : o.a₀ = u.knot z P
  mass : o.W = u.M
  value : o.A = u.numerator z P/(u.steps z P).d
  slope : o.k = (u.steps z P).s/u.numerator z P

theorem blend_bounds {x y : ℝ} (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (h : x ≤ y) :
    x ≤ blend x y P ∧ blend x y P ≤ y := by
  unfold blend
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right h p₀],
    by linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr p₁)]⟩

namespace GoodTariff
variable (t : GoodTariff z b u)
include t

theorem L0 : 0 < z.L := t.l.trans_le t.lL
theorem caps : Caps u.C u.H u.M (1-z.L) := by
  refine ⟨t.cp,t.hp,t.mp,sub_nonneg.mpr t.L,sub_lt_self _ t.L0,?_⟩
  rw [sub_sub_cancel]
  exact t.joint

theorem q0 (_p₀ : 0 ≤ P) (p₁ : P ≤ 1) : 0 < u.q P := by
  have g := mul_le_mul_of_nonneg_right t.qq (sub_nonneg.mpr p₁)
  unfold Tariff.q blend
  linarith only [g,t.qp]

theorem z0 (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : 0 < u.floor P :=
  t.zp.trans_le (blend_bounds p₀ p₁ t.zz).1

theorem knot0 (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : 0 < u.knot z P :=
  div_pos (add_pos (t.q0 p₀ p₁) (t.z0 p₀ p₁)) t.L0

theorem knot_eq (P : ℝ) : (1-(1-z.L))*u.knot z P = u.q P+u.floor P := by
  rw [sub_sub_cancel,Tariff.knot,mul_div_cancel₀ _ t.L0.ne']

theorem gap (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : u.knot z P < u.C+u.H*u.knot z P := by
  have a : Flat (fun v => u.C+(u.H-1)*u.knot z v) := by
    intro x y g
    dsimp only [Tariff.knot,Tariff.q,Tariff.floor,blend]
    ring
  have w := a.positive p₀ p₁ t.go t.gi
  linarith only [w]

theorem valid (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    Valid u.C u.H u.M (1-z.L) (u.knot z P) (u.steps z P) :=
  LinkPrice.valid t.caps 5 (t.knot0 p₀ p₁) (t.gap p₀ p₁)

theorem origin (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : u.q P ≤ (1-(1-z.L))*u.knot z P := by
  rw [t.knot_eq]
  exact le_add_of_nonneg_right (t.z0 p₀ p₁).le

theorem numerator (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : 0 < u.numerator z P := by
  have g := t.valid p₀ p₁
  have a := (t.origin p₀ p₁).trans (mul_le_of_le_one_left (t.knot0 p₀ p₁).le
    (sub_le_self 1 t.caps.g0))
  exact add_pos_of_pos_of_nonneg g.pos (mul_nonneg (sub_nonneg.mpr a) g.nonneg)

theorem build (p : Place m r z) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    ∃ o : Offer m r, Matches z u P o := by
  have l : lam m r ≤ 1-(1-z.L) := by rw [sub_sub_cancel]; exact p.lam_upper
  obtain ⟨g,h,w⟩ := quote t.caps (lam_pos p.hm2 p.hr) l (t.q0 p₀ p₁).le
    (t.origin p₀ p₁) (t.knot_eq P).le (t.knot0 p₀ p₁) (t.gap p₀ p₁) (t.valid p₀ p₁)
  exact ⟨⟨u.C,u.H,u.M,u.knot z P,u.q P,u.floor P,_,_,g,h,(t.q0 p₀ p₁).le,p.cover t,w⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

end GoodTariff

#print axioms GoodTariff.caps
#print axioms GoodTariff.valid
#print axioms GoodTariff.numerator
#print axioms GoodTariff.build
end Erdos1020.Slice.LinkPrice
