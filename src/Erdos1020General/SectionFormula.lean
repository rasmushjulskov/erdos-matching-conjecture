import Erdos1020General.SectionPacket
import Erdos1020General.PencilOps

/-! A formula over abstract arithmetic for the two scalar comparisons.
The last degree is divided by the available lower density. Its two occurrences
are polarized, so two endpoint triples control the entire lower bound. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
open scoped Traces.Pencil.Calc.Arithmetic
open Traces.Pencil.Calc.Arithmetic
variable {α : Type} [Arithmetic α]

structure Factors (α : Type) where
  x : α
  y : α
  b : α
  B : α
  R : α
  d : α
  rho : α
  c : α
  F : α
  theta : α
  xi : α
  beta : α
  keep : α
  drop : α
  tau : α
  phi : α
  zeta : α
  start : α

structure Advice (α : Type) where
  w : α
  gamma : α
  t : α
  dist : α
  prod : α

namespace Factors
variable (a : Factors α)

def params (q : Data α) : Factors α :=
  let x := q.x
  let y := q.y
  let b := q.b
  let B := q.B
  let R := 1-y
  let d := 1-x*y
  let rho := x/d
  let c := x*R/(1-2*x*y)
  let F := 1+x*R
  let theta := (1-B*R)/(1-x*R)
  let beta := B*R+(F-x/B)-2*(x*R)*theta
  ⟨x,y,b,B,R,d,rho,c,F,theta,x*theta,beta,1-rho*(1-B)/B,rho*R,
    x/(1-2*x*y),(1-x)/(2*(7/10)),q.change/b,b*y/(1-y+b*y)+3/10⟩

def pi (e : α) := a.y*a.F*(1-a.b)*(1-(1-a.b)*(1-e))
def q (e : α) := (a.B+(1-a.B)*e/(1+a.rho))/a.b
def base (v : Advice α) (e : α) := a.b*a.q e-(1+a.B*e)*a.zeta+a.x*v.gamma
def mu (e : α) := 1-a.B+(a.B-a.b)*(1-e)
def top (v : Advice α) (e : α) :=
  ((a.b*(1-a.b)+Arithmetic.square (a.B-a.b)*e-Arithmetic.square a.B*a.pi e)/a.b -
    a.mu e * a.zeta - a.base v e)/(a.b*(1-Arithmetic.square a.x))

def hbar (i : α) := a.F*(1-a.b)-a.x*a.R*((1-a.b)*i)

def energyLoss (e i j : α) :=
  let b := a.b
  let Z := (1-a.B)*(1+a.rho)
  let g := 1-4/5-Z
  let m := fun z => g*a.hbar z+a.phi*((1-b)*z)-b*Z
  b*Arithmetic.square Z+(a.hbar j-(1-b)*j)*Arithmetic.square g+(1-b)*j*Arithmetic.square (g+a.phi) -
    (1-e)*m i*m j

def crossFloor (e i j : α) :=
  let A := 1-a.B
  let Z := A*(1+a.rho)
  let w := 7/10
  let p := (1-a.b)*i
  let h := a.hbar j
  let z := Z-A+(1-e)*((1-Z)*h-a.b*Z)+a.keep*a.x*(A-(1-e)*h)
  (2*w*p*z-a.drop*a.x*p*(1-(1-e)*((1-a.b)*j))-Arithmetic.square w*a.tau*a.energyLoss e i j) /
    (2*w*(4/5-a.x*a.keep))

def sideCost (v : Advice α) (e i j : α) :=
  let A := 1-a.B
  let h := 1-a.b
  let p := h*i
  A*h-a.theta*Arithmetic.square h*(1-e) +
    (A*(1-a.x/a.B)*p - a.beta*(p*(1-e)*a.hbar j-v.w*a.crossFloor e i j))/a.F

def polar (v : Advice α) (e i j : α) :=
  let A := 1-a.B
  a.d/a.b*a.sideCost v e i j +
    a.xi*a.zeta*((1-a.b)*(1-e)-A*e) -
    a.xi*(Arithmetic.square A/a.b)*(a.c*(e-a.pi e)/(1-a.c)) -
    (1-a.xi)*a.base v e

def halfLow := a.c*(1-a.x)/2
def halfHigh := a.c*(1+a.x)/2

def price (v : Advice α) (e : α) :=
  let B := a.B
  let b := a.b
  B/(1+a.halfLow) * (a.halfHigh*(v.t*(e-a.pi e)+a.top v e/v.t)/2 +
    a.halfLow*((a.zeta+(B-b)/b)*e-B/b*a.pi e))

def lineMargin (v : Advice α) (e : α) :=
  a.x*(v.gamma-v.dist-v.prod) - a.price v e

def distMargin (v : Advice α) (e : α) :=
  4*a.q e*a.x*v.dist - (Arithmetic.square a.x*a.top v e + (1-e)*Arithmetic.square a.zeta)

def C := 2*(1-a.B)-1
def size (e : α) := (1-a.b)*(1-e)+a.C*e
def normCap :=
  let K := a.size a.start
  Arithmetic.square (Arithmetic.square (1-a.B))*K/(4*Arithmetic.square (Arithmetic.square a.b)*(a.C+K))
def charge := a.theta*Arithmetic.square (1-a.B)/(a.b*(1-a.c)*(1-a.xi))
def prodMargin (v : Advice α) (e : α) :=
  4*a.charge*v.prod*Arithmetic.square (a.q e)*(1-e) - Arithmetic.square ((1-a.B)/a.F)*a.normCap

end Factors

#print axioms Factors.polar
#print axioms Factors.price
#print axioms Factors.params
end Erdos1020.Slice.Ordered.Sections
