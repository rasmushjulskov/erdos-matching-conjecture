import Erdos1020General.DyadBinary
import Erdos1020General.DyadValues

/-! Form the finite list of parameter pieces directly from the proved covering trees. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Erdos1020.Domains Slice.Traces.Moments Symbolic

def spanOf (a b : Fraction) : Span := ⟨a.num,a.den,b.num,b.den⟩

def horizontal (r : ℕ) (s : Segment) : Spot :=
  if s.lo.num = 1 ∧ s.hi.num = 1 ∧ s.lo.den = s.hi.den then
    .fixed s.lo.den r
  else .horizontal r (spanOf s.lo s.hi)

def vertical (m : ℕ) (s : Segment) : Spot :=
  if s.lo.num = 1 ∧ s.hi.num = 1 ∧ s.lo.den = s.hi.den then
    .fixed m s.lo.den
  else .vertical m (spanOf s.lo s.hi)

def rectangles : Mesh → Box → List Spot
  | .leaf,b => [.corner (spanOf b.x0 b.x1) (spanOf b.y0 b.y1)]
  | .x a l h,b => rectangles l {b with x1 := a} ++ rectangles h {b with x0 := a}
  | .y a l h,b => rectangles l {b with y1 := a} ++ rectangles h {b with y0 := a}

def pairs : List Spot :=
  (List.range' 2 22).flatMap fun m => (List.range' 3 21).map (Spot.fixed m)

def strips (f : ℕ → Segment → Spot) (start : ℕ) (l : List (List Segment)) :=
  l.zipIdx.flatMap fun (row,i) => row.map (f (start+i))

def roster (z : Region) : List Spot :=
  let p := plan z
  pairs ++ (tri z).map (vertical 2) ++ p.four.map (vertical 3) ++
    strips horizontal 3 p.varyingRows ++ strips vertical 4 p.varyingRank ++
    rectangles p.mesh corner

def Spot.area : Spot → Wire.Area
  | .fixed m r => Wire.area m r
  | .horizontal r _ => Wire.area 24 r
  | .vertical m _ => Wire.area m 24
  | .corner .. => .corner

def group (z : Region) (a : Wire.Area) :=
  (roster z).filter (fun p => decide (p.area = a))

def denominator (a : Wire.Area) (z : Region) : ℕ :=
  match a,z with
  | .corner,.low => 16
  | _,_ => 1000

def costs (a : Wire.Area) (z : Region) :=
  (fees ((sample a).1+1) (sample a).2 z).toArray

def panels (a : Wire.Area) (z : Region) := shapes ((sample a).1+1) z

structure Table where
  layout : Layout
  compiled : Compiled
  ds : List ℕ
  den : ℕ
  caps : Array ℕ

def setup (a : Wire.Area) (z : Region) : Option Table := do
  let l ← active a z
  let c ← compile (reversed Gate.bank) l.palette
  return ⟨l,c,panels a z,denominator a z,costs a z⟩

def Table.score (t : Table) (p : Spot) (h : Hints) :=
  p.score t.ds t.den t.caps t.layout t.compiled h

def Table.read (t : Table) (p : Spot) (a : ByteArray) :=
  if a.size = Binary.extent p t.ds then t.score p (Binary.hints p t.ds a)
  else Score.mk 0 false

def run (z : Region) (a : Wire.Area) (h : Spot → ByteArray) : Bool :=
  match setup a z with
  | none => false
  | some t => (group z a).all fun p => (t.read p (h p)).passes

def areas : List Wire.Area := [.four,.grid,.x,.y,.corner]
def zones : List Region := [.low,.middle,.far,.small,.medium,.large]

def verify (h : Region → Spot → ByteArray) : Bool :=
  zones.all fun z => areas.all fun a => run z a (h z)

#print axioms roster
#print axioms group
#print axioms setup
#print axioms Table.read
#print axioms run
#print axioms verify
end Erdos1020.Dyad
