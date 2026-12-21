import Erdos1020General.DyadSeries

/-! Choose an enclosure on a pair, a reciprocal strip, or a box. -/

namespace Erdos1020.Dyad

structure Span where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr

def Span.axis (p : Span) (g : Grid) (i : Nat) : Ball :=
  if p.b = 0 ∨ p.d = 0 ∨ g.order < degree g.step i then Ball.reject else
    let u := p.a*p.d
    let v := p.c*p.b
    let den := 2*p.b*p.d
    let a := Ball.fraction (u+v) den
    let w := Ball.fraction ((v:Int)-u) den
    a.add (Ball.product g w (Ball.raw i unit))

inductive Spot where
  | fixed (m r : Nat)
  | horizontal (r : Nat) (x : Span)
  | vertical (m : Nat) (y : Span)
  | corner (x y : Span)
  deriving Repr

namespace Spot

def grid : Spot → Grid
  | .fixed .. => ⟨1,0⟩
  | .corner .. => ⟨15,6⟩
  | _ => ⟨1,10⟩

def factors : Spot → Nat
  | .fixed .. => 0
  | .corner .. => 4
  | _ => 7

def make (g : Grid) : Spot → Inputs
  | .fixed m r => Make.fixed g m r
  | .horizontal r x => Make.lineX g (x.axis g 1) r
  | .vertical m y => Make.lineY g (y.axis g 1) m
  | .corner x y => Make.corner g (x.axis g 15) (y.axis g 1)

def test (ds : List Nat) (den : Nat) (caps : Array Nat) (p : Spot) : Test :=
  ⟨p.grid,p.factors,ds,den,caps⟩

def score (p : Spot) (ds : List Nat) (den : Nat) (caps : Array Nat)
    (l : Symbolic.Layout) (c : Compiled) (h : Hints) :=
  let a := p.test ds den caps
  if a.room then a.run l c (p.make p.grid) h else Score.mk 0 false

end Spot

#print axioms Span.axis
#print axioms Spot.make
#print axioms Spot.score
end Erdos1020.Dyad
