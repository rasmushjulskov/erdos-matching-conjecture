import Erdos1020General.SectionFactors

/-! Center the last-point variance at the most frequent value. Every correction
now carries the vanishing factor 1−e. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem energy_real (A d b e h p s z : ℝ) :
    variance A d (1-b*(1-e)) ((1-e)*h) ((1-e)*p) s z =
    let Z := A*(1+d)
    let g := 1-s-Z
    (1-e)*(b*Z^2+(h-p)*g^2+p*(g+z)^2 -
      (1-e)*(g*h+z*p-b*Z)*(g*h+z*p-b*Z)) := by
  dsimp only [variance,law,center]
  generalize A*(1+d) = Z
  ring

theorem cost_real (A d b e h : ℝ) :
    meanCost A d (1-b*(1-e)) ((1-e)*h) =
    let Z := A*(1+d)
    Z-A+(1-e)*((1-Z)*h-b*Z) := by
  dsimp only [meanCost]
  ring

theorem floor_eq (e i : ℝ) :
    let a := actual n k r
    floorC n k r (densityG k r e) ((1-e)*a.hbar i) ((1-e)*((1-a.b)*i)) =
      (1-e)*a.crossFloor e i i := by
  intro a
  have g : densityG k r e = 1-a.b*(1-e) := by
    change 1-a.b+a.b*e = _
    ring
  rw [g, floorC, energy_real, cost_real]
  let Z := (1-a.B)*(1+a.rho)
  let p := (1-a.b)*i
  let h := a.hbar i
  let z := Z-(1-a.B)+(1-e)*((1-Z)*h-a.b*Z)
  let w : ℝ := 7/10
  change benefit a.x (1-a.B) a.tau a.drop a.keep ((1-e)*a.energyLoss e i i) w z
      ((1-e)*p) ((1-e)*h) / (2*w*(4/5-a.x*a.keep)) =
    (1-e)*((2*w*p*(z+a.keep*a.x*((1-a.B)-(1-e)*h)) -
      a.drop*a.x*p*(1-(1-e)*p) - w^2*a.tau*a.energyLoss e i i)/(2*w*(4/5-a.x*a.keep)))
  unfold benefit
  ring

theorem side_eq (v : Advice ℝ) (e i : ℝ) :
    let a := actual n k r
    side n k r (densityG k r e) (densityH k r e) ((1-e)*((1-a.b)*i)) v.w =
      (1-e)*a.sideCost v e i i := by
  intro a
  have f : factor k r*densityH k r e - 1/(k:ℝ)*R r*((1-e)*((1-a.b)*i)) =
      (1-e)*a.hbar i := by
    change a.F*((1-a.b)*(1-e))-a.x*a.R*((1-e)*((1-a.b)*i)) =
      (1-e)*(a.F*(1-a.b)-a.x*a.R*((1-a.b)*i))
    ring
  dsimp only [side]
  rw [f,floor_eq]
  let A := 1-a.B
  let h := 1-a.b
  let p := h*i
  change A*(h*(1-e)) - a.theta*(h*(1-e))^2 +
      (A*(1-a.x/a.B)*((1-e)*p) -
        a.beta*((1-e)*p*((1-e)*a.hbar i)-v.w*((1-e)*a.crossFloor e i i)))/a.F =
    (1-e)*(A*h-a.theta*h^2*(1-e) +
      (A*(1-a.x/a.B)*p - a.beta*(p*(1-e)*a.hbar i-v.w*a.crossFloor e i i))/a.F)
  ring

theorem slack_eq (e : ℝ) :
    meanU n k r e = -(actual n k r).zeta * (1-e) := by
  dsimp only [actual,meanU]
  ring

#print axioms energy_real
#print axioms floor_eq
#print axioms side_eq
#print axioms slack_eq
end
end Erdos1020.Slice.Ordered.Sections
