import Erdos1020General.PencilInput

/-! Pointwise cancellation of the terms with a varying row weight. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

structure Obs where
  z : ℝ
  v : ℝ
  x : ℝ
  y : ℝ
  l : ℝ

namespace Obs
variable (o : Obs) (s : Point) (a : Control)

def W := s.b*o.z - s.A*o.v
def D0 := 1-s.b*o.z-s.B*o.v
def U := s.u + o.x
def J := s.b*o.x-s.A*o.y

def boundary := o.l * (o.W s*o.U s - s.rho*(s.A-s.b*o.z)*o.J s/s.b)

def localCost :=
    o.W s*(a.W s).quad o.x o.y o.l 0 +
    o.D0 s*(a.D0 s).quad o.x o.y o.l 1 +
    o.v*(a.V s).quad o.x o.y o.l 1 +
    a.beta*(o.v*o.U s) + a.gamma*(o.v*(s.theta+s.rho*o.J s))

structure Allowed : Prop where
  W : 0 ≤ o.W s
  D0 : 0 ≤ o.D0 s
  V : 0 ≤ o.v
  first : 0 ≤ o.v*o.U s
  second : 0 ≤ o.v*(s.theta+s.rho*o.J s)

theorem nonneg (ok : o.Allowed s) (h : a.Valid s) : 0 ≤ o.localCost s a :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg ok.W (h.shared _ _ _)) (mul_nonneg ok.D0 (h.miss _ _ _)))
    (mul_nonneg ok.V (h.extra _ _ _))) (mul_nonneg h.beta ok.first))
    (mul_nonneg h.gamma ok.second)

def raw :=
  a.l*(o.l*o.l) + (2*a.t)*(o.l*o.x) + (2*a.w)*(o.l*o.y) +
    a.p.a*(o.x*o.x) + (2*a.p.b)*(o.x*o.y) + a.p.c*(o.y*o.y) +
    (s.u+2*a.j)*o.l + (-2*s.b*a.j)*(o.l*o.z) + 2*(a.k-s.B*a.j)*(o.l*o.v) +
    (2*a.f)*o.x + (2*a.g)*o.y + (a.Z s).a*(o.z*o.x) +
    (2*((a.Z s).b+s.b*a.g))*(o.v*o.x) - (2*s.b*a.g)*(o.z*o.y) + (a.Z s).c*(o.v*o.y) +
    a.cd*(o.D0 s) + (a.cv+a.beta*s.u+a.gamma*s.theta)*o.v

theorem boundary_sum (b : 0 < s.b) :
    o.boundary s =
      o.W s*o.l*(s.u+(1+s.rho*s.B)*o.x-s.rho*s.A*s.B/s.b*o.y) +
      o.D0 s*o.l*(-s.rho*s.A*o.x+s.rho*s.A^2/s.b*o.y) := by
  simp only [boundary,U,J,W,D0,Point.A]
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem cancellation (b : 0 < s.b) :
    o.localCost s a + o.boundary s = o.raw s a := by
  rw [o.boundary_sum s b]
  simp only [localCost,raw,Control.W,Control.D0,Control.V,Control.r0,Control.r1,
    Block.quad,Sym.quad,Obs.U,Obs.J,Obs.W,Obs.D0,Point.A,Control.Z]
  ring

theorem pay (b : 0 < s.b) (ok : o.Allowed s) (h : a.Valid s) :
    o.boundary s ≤ o.raw s a := by
  rw [← o.cancellation s a b]
  exact le_add_of_nonneg_left (o.nonneg s a ok h)

end Obs

#print axioms Obs.nonneg
#print axioms Obs.boundary_sum
#print axioms Obs.cancellation
#print axioms Obs.pay
end Erdos1020.Slice.Traces.Pencil
