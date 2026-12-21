import Erdos1020General.SectionTransfer
import Erdos1020General.WeightSharp

/-! Factoring out x from the two costs makes it possible to include x = 0
in an enclosing interval. A previous weight-ratio bound absorbs the remaining square. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

section
variable {α : Type} [Arithmetic α]
open scoped Arithmetic
open Arithmetic

def Factors.loRate (a : Factors α) := a.R/(1-2*a.x*a.y)*(1-a.x)/2
def Factors.hiRate (a : Factors α) := a.R/(1-2*a.x*a.y)*(1+a.x)/2

def Factors.ratePrice (a : Factors α) (v : Advice α) (e : α) :=
  let B := a.B
  let b := a.b
  B/(1+a.halfLow) * (a.hiRate*(v.t*(e-a.pi e)+a.top v e/v.t)/2 +
    a.loRate*((a.zeta+(B-b)/b)*e-B/b*a.pi e))

def Factors.rateLine (a : Factors α) (v : Advice α) (e : α) :=
  v.gamma-v.dist-v.prod-a.ratePrice v e

def Factors.rateDist (a : Factors α) (v : Advice α) (e : α) :=
  4*a.q e*v.dist - a.x*(a.top v e+(1-e))

end

noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ}

structure Scale (a : Factors ℝ) : Prop where
  x0 : 0 < a.x
  edge : a.c = a.x*a.R/(1-2*a.x*a.y)
  square : a.zeta^2 ≤ a.x^2

theorem scaling (hk : 4 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    Scale (actual n k r) := by
  have b := basic (by omega) hr pop
  refine ⟨b.x0,lo_eq (by omega) hr pop,?_⟩
  let p := lowWeight (k+1) r
  let D := lowWeight k r - p
  have d0 : 0 ≤ D := (show 0 ≤ 1/(6*(k:ℝ)*(k+1)) by positivity).trans
    (Weights.delta (by omega) (by omega))
  have p0 : 0 < p := b.b0
  have d1 : D ≤ p*(xParam k)^2 := Weights.delta_cap hk (by omega)
  have x0 := x_pos (by omega : 2 ≤ k)
  have q : 0 < rate n r := b.rho
  have x : xParam k ≤ rate n r := by
    have e : xParam k / rate n r = gap k r := inverse_rate (by omega) (by omega) pop
    rw [← div_le_one q,e,gap]
    exact sub_le_self _ (by positivity)
  have upper : D/rate n r/p ≤ xParam k := by
    rw [div_le_iff₀ p0,div_le_iff₀ q]
    linarith only [d1,mul_le_mul_of_nonneg_left x (mul_pos p0 x0).le]
  exact pow_le_pow_left₀ (div_nonneg (div_nonneg d0 q.le) p0.le) upper 2

theorem Scale.line (d : Scale a) {e : ℝ} (h : 0 < a.rateLine v e) :
    0 < a.lineMargin v e := by
  have l : a.halfLow = a.x*a.loRate := by
    change a.c*(1-a.x)/2 = a.x*(a.R/(1-2*a.x*a.y)*(1-a.x)/2)
    rw [d.edge]
    ring
  have u : a.halfHigh = a.x*a.hiRate := by
    change a.c*(1+a.x)/2 = a.x*(a.R/(1-2*a.x*a.y)*(1+a.x)/2)
    rw [d.edge]
    ring
  have eq : a.price v e = a.x*a.ratePrice v e := by
    let B := a.B
    let b := a.b
    let p := v.t*(e-a.pi e)+a.top v e/v.t
    let q := (a.zeta+(B-b)/b)*e-B/b*a.pi e
    change B/(1+a.halfLow)*(a.halfHigh*p/2+a.halfLow*q) =
      a.x*(B/(1+a.halfLow)*(a.hiRate*p/2+a.loRate*q))
    rw [l,u]
    ring
  change 0 < a.x*(v.gamma-v.dist-v.prod)-a.price v e
  rw [eq,← mul_sub]
  exact mul_pos d.x0 h

theorem Scale.dist (d : Scale a) {e : ℝ} (he : e ≤ 1) (h : 0 < a.rateDist v e) :
    0 < a.distMargin v e := by
  change 0 < 4*a.q e*v.dist - a.x*(a.top v e+(1-e)) at h
  change 0 < 4*a.q e*a.x*v.dist - (a.x^2*a.top v e+(1-e)*a.zeta^2)
  linarith only [mul_pos d.x0 h,mul_le_mul_of_nonneg_left d.square (sub_nonneg.mpr he)]

end

#print axioms scaling
#print axioms Scale.line
#print axioms Scale.dist
end Erdos1020.Slice.Ordered.Sections
