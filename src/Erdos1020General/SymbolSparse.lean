import Erdos1020General.SymbolOrder

/-! The executable part of the sparse polynomial operations. -/

namespace Erdos1020.Symbolic
variable {K α β : Type}

abbrev Terms (K α : Type) := List (K × α)

structure AddRules (K α : Type) where
  le : K → K → Bool
  add : α → α → α
  zero : α → Bool

structure Rules (K α : Type) extends AddRules K α where
  join : K → K → K
  times : α → α → α
  opposite : α → α

namespace AddRules
variable [DecidableEq K] (a : AddRules K α)

def put (i : K) (x : α) (t : Terms K α) :=
  if a.zero x then t else (i,x)::t

def collect (x : K × α) : Terms K α → Terms K α
  | [] => a.put x.1 x.2 []
  | y::t => if x.1 = y.1 then a.put x.1 (a.add x.2 y.2) t
            else a.put x.1 x.2 (y::t)

def squeeze (l : Terms K α) := l.foldr a.collect []

def sum (l t : Terms K α) : Terms K α :=
  if l.isEmpty then t else if t.isEmpty then l else
    a.squeeze (Sequence.merge l t fun x y => a.le x.1 y.1)

end AddRules

namespace Rules
variable [DecidableEq K] (a : Rules K α)

def timesEach (x : K × α) (t : Terms K α) : Terms K α :=
  t.map fun y => (a.join x.1 y.1, a.times x.2 y.2)

def product (l t : Terms K α) : Terms K α :=
  a.squeeze (Sequence.sort (l.flatMap fun x => a.timesEach x t) fun x y => a.le x.1 y.1)

def minus (l : Terms K α) : Terms K α := l.map fun x => (x.1,a.opposite x.2)

end Rules

structure Power where
  m : Nat := 0
  r : Nat := 0
  b : Nat := 0
  B : Nat := 0
  bt : Nat := 0
  Bt : Nat := 0
  g : Nat := 0
  deriving DecidableEq, Repr, BEq

abbrev P := Terms Power Int

namespace Power

/-- This number is a sorting hint. Equality is always checked on all seven fields. -/
def index (d : Power) :=
  (((((d.m*256+d.r)*256+d.b)*256+d.B)*256+d.bt)*256+d.Bt)*256+d.g

def join (x y : Power) : Power :=
  ⟨x.m+y.m,x.r+y.r,x.b+y.b,x.B+y.B,x.bt+y.bt,x.Bt+y.Bt,x.g+y.g⟩

def minus (x y : Power) : Power :=
  ⟨x.m-y.m,x.r-y.r,x.b-y.b,x.B-y.B,x.bt-y.bt,x.Bt-y.Bt,x.g-y.g⟩

end Power

namespace P
def rules : Rules Power Int where
  le x y := decide (x.index ≥ y.index)
  add x y := x+y
  zero x := decide (x=0)
  join := Power.join
  times x y := x*y
  opposite x := -x

def literal (n : Nat) : P := if n = 0 then [] else [({},n)]
def plus (p q : P) := rules.sum p q
def neg (p : P) := rules.minus p
def mul (p q : P) : P :=
  if p = literal 1 then q else if q = literal 1 then p else rules.product p q

def power (p : P) : Nat → P
  | 0 => literal 1
  | n+1 => mul p (power p n)

/-- Division may add a short polynomial to a long remainder many times.
Stop the merge at the first unmodified suffix. -/
def quick : Nat → P → P → P
  | _, t, [] => t
  | _, [], y => y
  | 0, t, u => plus t u
  | n+1, (a,u)::l, (b,v)::r =>
    if a = b then rules.put a (u+v) (quick n l r)
    else if a.index > b.index then (a,u)::quick n l ((b,v)::r)
    else (b,v)::quick n ((a,u)::l) r

/-- Long division only suggests an answer. Fuel, ordering and guesses
do not enter the proof of correctness. -/
def trial (q : P) (j : Power) (y : Int) : Nat → P → P → Option P
  | _, [], acc => some acc.reverse
  | 0, _::_, _ => none
  | fuel+1, (i,x)::t, acc =>
    let k := i.minus j
    let a := x / y
    if a = 0 ∨ k.join j ≠ i ∨ a*y ≠ x then none else
    let b := rules.timesEach (k,-a) q
    trial q j y fuel (quick 256 t b) ((k,a)::acc)

def guess (p q : P) : Option P :=
  match q with
  | [] => none
  | (j,y)::t => trial t j y (p.length*2 + 20) p []

def quotient (p q : P) : Option P :=
  match guess p q with
  | none => none
  | some a => if mul a q = p then some a else none

end P

#print axioms AddRules.sum
#print axioms Rules.product
#print axioms P.quotient
end Erdos1020.Symbolic
