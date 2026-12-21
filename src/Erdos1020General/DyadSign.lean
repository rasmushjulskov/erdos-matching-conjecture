import Erdos1020General.DyadGram

/-! An integer upper bound for the weighted sum on the whole box. -/

namespace Erdos1020.Dyad

namespace Packed

def top (s d : Nat) (a : Packed) : Int :=
  let l := a.read s d
  let c := centre l
  c + (size l : Int) - c.natAbs

end Packed

structure Score where
  val : Int
  ok : Bool
  deriving Repr

namespace Score

def add (a b : Score) : Score := ⟨a.val+b.val,a.ok && b.ok⟩
def zero : Score := ⟨0,true⟩
def scale (a : Score) (n : Nat) : Score := ⟨(n:Int)*a.val,a.ok⟩

def cost (s d cap : Nat) (a : Ball) : Score :=
  ⟨((cap*(size (a.data.read s d)+a.err):Nat):Int),a.ok && a.data.safe⟩

def main (s d den cap : Nat) (c v : Ball) : Score :=
  if v.data.top s d < 0 then
    let r := (c.data.times den).add v.data
    ⟨r.top s d + ((den*(c.err+cap*v.err):Nat):Int),
      c.ok && v.ok && v.data.safe && r.safe⟩
  else
    let h : Score := ⟨c.data.top s d + c.err,c.ok && c.data.safe⟩
    (h.add (cost s d cap v)).scale den

def get (caps : Array Nat) (j : Nat) := caps[j]?.getD 0

def tailCost (s d : Nat) (caps : Array Nat) (l : List Ball) (i : Nat) :=
  (l.zipIdx i).foldr (fun q b => (cost s d (get caps q.2) q.1).add b) zero

def final (s d den : Nat) (caps : Array Nat) : List Ball → Score
  | c::x::y::z::v::rest =>
    let head := main s d den (get caps 4) c v
    let others := (tailCost s d caps [x,y,z] 1).add (tailCost s d caps rest 5)
    head.add (others.scale den)
  | _ => ⟨0,false⟩

def passes (a : Score) := a.ok && decide (a.val < 0)

end Score

structure Test where
  g : Grid
  degree : Nat
  ds : List Nat
  den : Nat
  caps : Array Nat

def Test.room (a : Test) : Bool :=
  decide (a.g.step = 1 ∨ a.degree+a.degree+a.g.order < a.g.step)

def Test.run (a : Test) (l : Symbolic.Layout) (c : Compiled) (v : Inputs) (h : Hints) :=
  let vals := coefficients a.g v c
  let rows := assemble a.g a.degree a.ds h l vals
  Score.final a.g.step (a.degree+a.degree+a.g.order) a.den a.caps rows

def Test.passes (a : Test) (l : Symbolic.Layout) (c : Compiled) (v : Inputs) (h : Hints) :=
  a.room && (a.run l c v h).passes

#print axioms Score.main
#print axioms Score.final
#print axioms Test.run
#print axioms Test.passes
end Erdos1020.Dyad
