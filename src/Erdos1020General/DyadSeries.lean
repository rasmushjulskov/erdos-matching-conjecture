import Erdos1020General.DyadMake

/-! Evaluate the two reciprocal-coordinate series with explicit tail allowances. -/

namespace Erdos1020.Dyad

namespace Make

def table (f : Nat → (Nat → Ball) → Ball) : Nat → Array Ball
  | 0 => #[]
  | i+1 =>
    let a := table f i
    a.push (f i (retrieve a))

def total (f : Nat → Ball) : Nat → Ball
  | 0 => zero
  | n+1 => (total f n).add (f n)

def powers (g : Grid) (y : Ball) : Nat → (Nat → Ball) → Ball
  | 0,_ => one
  | j+1,f => mul g (f j) y

def geometrical (g : Grid) (r : Ball) : Nat → (Nat → Ball) → Ball
  | 0,_ => zero
  | j+1,f => mul g (one.add (f j)) r

def moment (g : Grid) (yp : Nat → Ball) (j : Nat) (f : Nat → Ball) :=
  let v := total (fun a => (mul g (yp (j-a)) (f a)).times (choose (j+1) a)) j
  mul g (one.sub v) (reci (j+1))

def coeff (g : Grid) (f gy : Nat → Ball) (j : Nat) :=
  let v := mul g (f (j+1)) (gy (j+1))
  mul g (v.times ((-1:Int)^(j+1+1))) (reci (j+1))

def horner (g : Grid) (x : Ball) (a : Nat → Ball) (k : Nat) : Nat → Ball
  | 0 => zero
  | n+1 => (a k).add (mul g x (horner g x a (k+1) n))

def nest (g : Grid) (x : Ball) (i : Nat) : Nat → Ball
  | 0 => one
  | n+1 => one.add (mul g (mul g x (nest g x (i+1) n)) (reci (i+1)))

def exp (g : Grid) (a : Ball) :=
  if a.ok && a.data.safe && decide (Ball.norm g a ≤ 2*unit) then
    (nest g a 0 60).widen 1
  else Ball.reject

def logs (g : Grid) (x y : Ball) (n : Nat) :=
  let yp := retrieve (table (powers g y) (n+1))
  let f := retrieve (table (moment g yp) (n+1))
  let gx := retrieve (table (geometrical g (Ball.inverse g (one.sub x))) (n+1))
  let gy := retrieve (table (geometrical g (Ball.inverse g (one.sub y))) (n+1))
  let a := (List.range n).toArray.map (coeff g f gy)
  let b := total (fun i => mul g (yp i) (reci (i+1))) (n+1)
  (b.neg.add (mul g x (horner g x (retrieve a) 0 n)),
    horner g x (fun j => mul g (retrieve a j) (gx (j+1))) 0 n)

def pair (g : Grid) (x y : Ball) :=
  let l := logs g x y 36
  let d := exp g (l.1.widen (2^32))
  let h := l.2.widen (2^38)
  let z := mul g (mul g x x) h
  let q := (nest g z 1 23).widen (2^12)
  let D := mul g d (one.add (mul g z q))
  pack g x y d D (mul g (mul g d h) q)

def corner (g : Grid) (x y : Ball) :=
  join g x y (pair g x y) (pair g x (prev g y))

end Make

#print axioms Make.table
#print axioms Make.logs
#print axioms Make.nest
#print axioms Make.exp
#print axioms Make.pair
#print axioms Make.corner
end Erdos1020.Dyad
