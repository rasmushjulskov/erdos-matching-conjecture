import Erdos1020General.DyadSign

/-! Parameter programs for a fixed pair and the two types of unbounded strips. -/

namespace Erdos1020.Dyad

namespace Make

def zero := Ball.literal 0
def one := Ball.literal 1
def reci (n : Nat) := Ball.fraction 1 n
def mul := Ball.product
def div := Ball.div

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => (n+1)*choose n k/(k+1)

def smaller (n a b : Nat) :=
  Ball.fraction (choose (n-max a b) (min a b)) (choose n (min a b))

def den (g : Grid) (y d : Ball) :=
  one.sub (div g (mul g d y) (one.sub y))

def weight (g : Grid) (y d : Ball) := div g d (den g y d)

def point (g : Grid) (k r : Nat) :=
  weight g (reci r) (smaller (k*r-1) (k-1) r)

abbrev Three := Ball × Ball × Ball

def join (g : Grid) (x y : Ball) (u v : Three) : Inputs :=
  ⟨x,y,u.1,u.2.1,v.1,v.2.1,div g u.2.2 (one.sub (mul g x y))⟩

def fixed (g : Grid) (m r : Nat) : Inputs :=
  let b := point g (m+1) r
  let B := point g m r
  let y := reci r
  join g (reci m) y (b,B,mul g (B.sub b) ((Ball.literal m).sub y))
    (point g (m+1) (r-1),point g m (r-1),zero)

def pack (g : Grid) (x y d D p : Ball) : Three :=
  let l := den g y d
  let h := den g y D
  (div g d l,div g D h,div g (mul g (mul g (one.sub (mul g x y)) x) p) (mul g l h))

def product (g : Grid) (f : Nat → Ball) : Nat → Ball
  | 0 => one
  | i+1 => mul g (product g f i) (f i)

def varying (g : Grid) (x : Ball) (r : Nat) :=
  product g (fun i => one.sub (Ball.inverse g ((Ball.literal r).add (x.times i)))) r

def delta (g : Grid) (x : Ball) (r : Nat) : Nat → Ball
  | 0 => zero
  | i+1 =>
    let u := (Ball.literal r).add (x.times i)
    let h := div g (Ball.literal i) (mul g (u.sub one) (u.sub (x.times r)))
    let q := delta g x r i
    q.add (mul g (one.add (mul g (mul g x x) q)) h)

def horizontal (g : Grid) (x : Ball) (r : Nat) : Three :=
  let d := varying g x r
  let q := delta g x r r
  pack g x (reci r) d (mul g d (one.add (mul g (mul g x x) q))) (mul g d q)

def other (g : Grid) (y : Ball) (k : Nat) :=
  product g (fun i => one.sub (Ball.inverse g ((Ball.literal k).sub (y.times (i+1))))) (k-1)

def vertical (g : Grid) (y : Ball) (m : Nat) : Three :=
  let b := weight g y (other g y (m+1))
  let B := weight g y (other g y m)
  (b,B,mul g (B.sub b) ((Ball.literal m).sub y))

def prev (g : Grid) (y : Ball) := div g y (one.sub y)

def lineX (g : Grid) (x : Ball) (r : Nat) :=
  join g x (reci r) (horizontal g x r) (horizontal g x (r-1))

def lineY (g : Grid) (y : Ball) (m : Nat) :=
  join g (reci m) y (vertical g y m) (vertical g (prev g y) m)

end Make

#print axioms Make.fixed
#print axioms Make.horizontal
#print axioms Make.vertical
#print axioms Make.lineX
#print axioms Make.lineY
end Erdos1020.Dyad
