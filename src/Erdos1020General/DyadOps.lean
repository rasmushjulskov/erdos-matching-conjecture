import Erdos1020General.DyadCore

/-! Round products onto the dyadic grid and validate reciprocal candidates by residuals. -/

namespace Erdos1020.Dyad

def ceiling (a b : Nat) := (a+b-1)/b

/-- Cut off all powers above the prescribed total degree, and pay for
every dropped term and every rounding error. -/
def cut (g : Grid) : Digits → Digits × Nat
  | [] => ([],0)
  | (i,x)::l =>
    let t := cut g l
    if degree g.step i ≤ g.order then
      let y := x >>> precision
      let rest := (x - (y <<< precision)).natAbs
      ((i,y)::t.1,rest+t.2)
    else (t.1,x.natAbs+t.2)

namespace Ball

def product (g : Grid) (a b : Ball) : Ball :=
  let p := a.data.mul b.data
  if a.ok && b.ok && p.safe then
    let loss := a.err*(b.data.bound+b.err)+a.data.bound*b.err
    let t := cut g (p.read g.step (g.order+g.order))
    ⟨Packed.fromDigits t.1,ceiling (loss+t.2) unit,true⟩
  else reject

def pow (g : Grid) (a : Ball) : Nat → Ball
  | 0 => literal 1
  | j+1 => product g (pow g a j) a

def fraction (n : Int) (d : Nat) : Ball :=
  if d = 0 then reject else
  let a := n <<< precision
  let q := a / (d:Int)
  ⟨Packed.scalar q,if a = q*d then 0 else 1,true⟩

/-- Newton iteration is an untrusted source of candidate digits. -/
def improve (g : Grid) (a : Ball) : Nat → Ball → Ball
  | 0, q => q
  | n+1, q =>
    let y := (product g a q).data
    let diff := (literal 2).sub ⟨y,0,true⟩
    let z := product g q diff
    improve g a n ⟨z.data,0,true⟩

def guess (g : Grid) (a : Ball) : Int :=
  let z := ((unit*unit:Nat):Int) / lowerPart a.data.z
  let k := if g.order = 0 then 0 else Nat.log2 g.order + 1
  (improve g ⟨a.data,0,true⟩ k ⟨Packed.scalar z,0,true⟩).data.z

def chosen (g : Grid) (z : Int) : Digits :=
  (chunks z 0 (g.order*g.step+1) 8).filter fun x => decide (degree g.step x.1 ≤ g.order)

def candidate (g : Grid) (z : Int) : Ball :=
  ⟨Packed.fromDigits (chosen g z),0,true⟩

def lower (g : Grid) (a : Ball) : Nat :=
  let digs := a.data.read g.step g.order
  2*(centre digs).natAbs - (size digs + a.err)

def norm (g : Grid) (a : Ball) : Nat := size (a.data.read g.step g.order) + a.err

def acceptInverse (g : Grid) (a : Ball) (z : Int) : Ball :=
  let c := candidate g z
  let defect := (literal 1).sub (product g a c)
  let low := lower g a
  if a.ok && a.data.safe && defect.ok && defect.data.safe && decide (0<low) then
    ⟨c.data,ceiling (norm g defect * unit) low,true⟩
  else reject

def inverse (g : Grid) (a : Ball) := acceptInverse g a (guess g a)
def div (g : Grid) (a b : Ball) := product g a (inverse g b)

def tight (g : Grid) (a : Ball) : Ball :=
  if a.ok && a.data.safe then
    let d := chosen g a.data.z
    let q := Packed.fromDigits d
    if q.z = a.data.z ∧ q.bound < half then ⟨q,a.err,true⟩ else reject
  else reject

end Ball

#print axioms cut
#print axioms Ball.product
#print axioms Ball.guess
#print axioms Ball.acceptInverse
#print axioms Ball.inverse
end Erdos1020.Dyad
