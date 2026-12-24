import Erdos1020General.LinkPriceSlackLower
import Erdos1020General.LinkPriceFees

/-! Four comparisons for the affine lower envelope, and the endpoints
of the price for the through degree. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}

structure LineData (α : Type) where
  G : α
  d : α
  mu : α
  m : α
  t : α
  x : α

def LineData.read (z : LineData Wire) : LineData ℝ :=
  ⟨z.G.value,z.d.value,z.mu.value,z.m.value,z.t.value,z.x.value⟩

section
variable {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α]

def LineData.base (c : LineData α) (z : Axis α) (e : α) := c.G+c.d*(e-z.el)

namespace Axis
variable (z : Axis α)
def extreme (e Γ : α) :=
  principal z.I z.R e+z.X*(z.row e+z.slack e Γ-z.loss e)

def mSlope := z.R*z.d*(1-2*z.xi/z.b₀)*z.a₀
def coeff := 1/z.b₀-z.Y-2*z.d*z.th₀/z.b+z.F*z.X*z.Z
def floor (e P : α) := z.d*(z.al₀*e-z.x2)-z.X*z.U*z.al*(1-e)*(1-P)
end Axis
end

structure CheckedLine (z : Axis ℝ) (b : Fees ℝ) (c : LineData ℝ) : Prop where
  gp : 0 < c.G
  dp : 0 < c.d
  bl : z.al*c.base z z.el ≤ principal z.I z.R z.el
  br : z.al*c.base z z.ef ≤ principal z.I z.R z.ef
  xl : z.al*c.base z z.el ≤ z.extreme z.el b.G
  xr : z.al*c.base z z.ef ≤ z.extreme z.ef b.G
  mp : 0 < c.m
  tp : 0 < c.t
  ml : c.m ≤ z.mSlope
  tl : c.t ≤ z.mSlope*z.R*z.u
  xt : c.t < c.x
  x0 : z.U*(z.al+z.u*z.coeff*z.a₀) ≤ z.s*c.x
  x1 : z.U*(z.al+z.u*z.coeff*z.ap) ≤ z.s*c.x
  mu : z.U*z.ap*z.u+z.X*c.x ≤ c.mu

open scoped Arithmetic in
def checkCheckedLine (z : Axis Wire) (b : Fees Wire) (c : LineData Wire) : Check :=
  (0 <ₒ c.G) &&ₒ
  (0 <ₒ c.d) &&ₒ
  (z.al*c.base z z.el ≤ₒ principal z.I z.R z.el) &&ₒ
  (z.al*c.base z z.ef ≤ₒ principal z.I z.R z.ef) &&ₒ
  (z.al*c.base z z.el ≤ₒ z.extreme z.el b.G) &&ₒ
  (z.al*c.base z z.ef ≤ₒ z.extreme z.ef b.G) &&ₒ
  (0 <ₒ c.m) &&ₒ
  (0 <ₒ c.t) &&ₒ
  (c.m ≤ₒ z.mSlope) &&ₒ
  (c.t ≤ₒ z.mSlope*z.R*z.u) &&ₒ
  (c.t <ₒ c.x) &&ₒ
  (z.U*(z.al+z.u*z.coeff*z.a₀) ≤ₒ z.s*c.x) &&ₒ
  (z.U*(z.al+z.u*z.coeff*z.ap) ≤ₒ z.s*c.x) &&ₒ
  (z.U*z.ap*z.u+z.X*c.x ≤ₒ c.mu)

set_option maxHeartbeats 1500000 in
theorem CheckedLine.sound (z : Axis Wire) (b : Fees Wire) (c : LineData Wire)
    (a : (checkCheckedLine z b c).claim) : CheckedLine z.read b.read c.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩

variable {c : LineData ℝ}

theorem flat_principal (z : Axis ℝ) : Flat (principal z.I z.R) := by
  intro u v t
  unfold principal
  ring

set_option maxHeartbeats 600000 in
theorem flat_extreme (z : Axis ℝ) (Γ : ℝ) : Flat (fun e => z.extreme e Γ) := by
  intro u v t
  dsimp only [Axis.extreme]
  rw [flat_principal]
  dsimp only [Axis.row,Axis.slack,Axis.loss,Axis.q]
  ring

namespace CheckedLine
variable (d : CheckedLine z b c)
include d

theorem positive (l : z.el ≤ e) : 0 < c.base z e :=
  add_pos_of_pos_of_nonneg d.gp (mul_nonneg d.dp.le (sub_nonneg.mpr l))

theorem ends (l : z.el ≤ e) (h : e ≤ z.ef) :
    z.al*c.base z e ≤ principal z.I z.R e ∧ z.al*c.base z e ≤ z.extreme e b.G := by
  have t : Flat (fun u => z.al*c.base z u) := by
    intro x y a
    unfold LineData.base
    ring
  exact ⟨affine_le t (flat_principal z) l h d.bl d.br,
    affine_le t (flat_extreme z b.G) l h d.xl d.xr⟩

theorem combine (p : Window z f e) (v : CheckedFees z b) :
    ratio f*c.base z e ≤ principal (ratio f) f.R e+f.x*(chargePart f e+slackPart f e b.G) := by
  obtain ⟨u,w⟩ := d.ends p.l p.h
  let L := z.row e+z.slack e b.G-z.loss e
  have h : z.al*c.base z e ≤ principal z.I z.R e+f.x*L := by
    rcases le_total L 0 with l|l
    · exact w.trans (add_le_add_right (mul_le_mul_of_nonpos_right p.x l) _)
    exact u.trans (le_add_of_nonneg_right (mul_nonneg p.g.x0.le l))
  have g := mul_le_mul_of_nonneg_left (add_le_add p.row_lower (p.slack_lower v.gamma)) p.g.x0.le
  refine (mul_le_mul_of_nonneg_right p.alH (d.positive p.l).le).trans (h.trans ?_)
  dsimp only [L]
  linarith only [g,p.principal_bound]

theorem standard (p : Window z f e) (v : CheckedFees z b) :
    carry f/f.F * (mass f e*c.base z e) ≤
      gamma f e-(1-f.xi)*((1-e)*goalRate f e b.G) := by
  rw [p.cancellation]
  have w := mul_le_mul_of_nonneg_left (d.combine p v) (mul_pos p.g.b0 p.ulo).le
  have h := mul_le_of_le_one_left (mul_pos p.mass0 (d.positive p.l)).le
    ((div_le_one p.g.F).mpr p.kept_F)
  refine h.trans ?_
  rw [← p.mass_id]
  linarith only [w]

end CheckedLine

#print axioms CheckedLine.sound
#print axioms flat_extreme
#print axioms CheckedLine.combine
#print axioms CheckedLine.standard
end Erdos1020.Slice.LinkPrice
