import Erdos1020General.PencilOps

/-! A formula over abstract arithmetic with two 12-entry lists and seven Bernstein coefficients. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open scoped Arithmetic
open Arithmetic
variable {α : Type} [Arithmetic α]

def pivot (a b c l i j f g k h : α) : α × α :=
  let d := a*c-square b
  let diag := fun x y => c*square x+2*(-b)*x*y+a*square y
  let cross := c*i*f+(-b)*(i*g+j*f)+a*j*g
  (d*l-diag i j,d*(l*h-square k)-h*diag i j-l*diag f g+2*k*cross+square (i*g-j*f))

def step (q : Data α) (z : α) : List α × α :=
  let x := q.x
  let y := q.y
  let b := q.b
  let B := q.B
  let A := 1-B
  let rho := x/(1-x*y)
  let c := x*(1-y)/(1-2*x*y)
  let d := c*(x*(1-2*y)/(1-3*x*y))
  let ell := (1-y)*(1-x*y)
  let e₀ := b*y/(1-y+b*y)
  let e := e₀+(1-e₀)*z
  let u := -q.change*(1-e)/b
  let h := (1-b)*(1-e)
  let g := 1-b+b*e
  let θ := 1-B/(1-y+B*y)-h
  let entry := fun (f i j k : α) => (f+2*x*i+3*y*j+e*k)/2000
  let fixed := fun (f i j : α) => (f+2*x*i+3*y*j)/2000
  let l := entry 735 202 (-1105) 6284
  let t := entry 271 173 1078 (-6365)
  let w := entry (-105) (-146) 323 (-338)
  let a := entry 726 (-18) (-980) 6446
  let v := entry 115 (-240) (-245) 334
  let o := entry 133 636 68 (-90)
  let j := entry 1344 730 (-2) (-52)
  let k := entry 125 (-124) (-206) 119
  let F := entry 1349 230 100 330
  let G := entry 25 (-741) 116 (-10)
  let β := entry 1779 1114 219 317
  let γ := entry 1 2735 0 0
  let c₀ := fixed 3627 194 245
  let f₀ := fixed 37 264 (-22)
  let cd := c₀+z*(fixed 4411 821 131-c₀)
  let cv := f₀+z*(fixed 10 382 1-f₀)
  let Z₁ := -2*b*F
  let Z₂ := -(1-c)*v-(w+k-B*j)/(1+c)
  let Z₃ := -(1-c)*o
  let r := Z₂+B*F+b*G-(β+rho*b*γ)/2
  let s := B*G+(rho*A*γ+Z₃)/2
  let M₁ := (c-d)*a+(-1)*Z₁
  let M₂ := (c-d)*v+(-1)*Z₂
  let M₃ := (c-d)*o+(-1)*Z₃
  let W := pivot a v o l (t-(1+rho*B)/2) (w+rho*A*B/b/2) 0 0 0 0
  let D := pivot a v o l (t+rho*A/2) (w-rho*square A/b/2) F G (j+u/2) cd
  let V := pivot a v o l t w r s (k+u/2) cv
  let eta := h-l-(1-square c)*a-(1+c)*Z₁-2*(t-b*j)
  let gg := g*(1-g)
  let gw := h*(1-g)
  let ww := ell*h*(1-h)
  let C₁ := (square A*gg+2*A*B*gw+square B*ww)/square b
  let C₂ := (A*(gg-gw)+B*(gw-ww))/b
  let C₃ := gg-2*gw+ww
  let charge := (square c*a+(-c)*Z₁)*C₁ + 2*(square c*v+(-c)*Z₂)*C₂ + (square c*o+(-c)*Z₃)*C₃
  let psi := charge+((1-g)*cd+e*cv+β*u*e+γ*θ*e)
  let star := (1+x-2*x*y)*(1-y)*square (1-B*x*y)/((1+x)*(1-x*y)*square (1-y+b*y))
  ([a,a*o-square v,M₁,M₁*M₃-square M₂,W.1,D.1,D.2,V.1,V.2,β,γ,eta],11/10*star*eta-psi)

def middle (a b c d : α) :=
  let i := 27*b-8*a-d
  let j := 27*c-a-8*d
  let u := (2*i-j)/18
  let v := (2*j-i)/18
  [a,(a+u)/2,(a+2*u+v)/4,(a+3*(u+v)+d)/8,(d+2*v+u)/4,(d+v)/2,d]

def program (q : Data α) :=
  let a := step q 0
  let b := step q (1/3)
  let c := step q (2/3)
  let d := step q 1
  a.1 ++ d.1 ++ middle a.2 b.2 c.2 d.2

def check (pos : α → Bool) (q : Data α) := (program q).all pos

#print axioms program
#print axioms check
end Erdos1020.Slice.Traces.Pencil.Calc
