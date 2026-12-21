import Erdos1020General.PencilRatio

/-! The two univariate products and their divided difference over any sound arithmetic. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Finset Parameters
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

section code
open scoped Arithmetic
open Arithmetic

def reci (i : ℕ) : α := 1/A.number i
def denom (y d : α) := 1-d*y/(1-y)
def weight (y d : α) := d/denom y d

def product (f : ℕ → α) : ℕ → α
  | 0 => 1
  | i+1 => product f i * f i

def varying (r : ℕ) (x : α) := product (fun i => 1-1/(A.number r+A.number i*x)) r
def other (m : ℕ) (y : α) := product (fun i => 1-1/(A.number m-(A.number i+1)*y)) (m-1)

def delta (r : ℕ) (x : α) : ℕ → α
  | 0 => 0
  | i+1 =>
    let u := A.number r+A.number i*x
    let h := A.number i/((u-1)*(u-A.number r*x))
    let q := delta r x i
    q + (1+square x*q)*h

def output (x y d D p : α) : Data α :=
  ⟨x,y,weight y d,weight y D,(1-x*y)*x*p/(denom y d*denom y D)⟩

def horizontal (r : ℕ) (x : α) :=
  let d := varying r x
  let q := delta r x r
  output x (reci r) d (d*(1+square x*q)) (d*q)

def vertical (m : ℕ) (y : α) : Data α :=
  let b := weight y (other (m+1) y)
  let B := weight y (other m y)
  ⟨reci m,y,b,B,(B-b)*(A.number m-y)⟩

end code

namespace Sound

variable (s : Sound R)
include s

theorem num (n : ℕ) : R (A.number n) (n:ℝ) := realNumber_eq n ▸ s.number n
theorem one : R (A.number 1) 1 := s.number 1
theorem reci (i : ℕ) : R (Calc.reci i) (reciprocal i) := s.ratio s.one (s.num i)

theorem product (f : ℕ → α) (g : ℕ → ℝ) (p : ∀ i, R (f i) (g i)) (n : ℕ) :
    R (Calc.product f n) (∏ i ∈ range n, g i) := by
  induction n with
  | zero => rw [prod_range_zero]; exact s.one
  | succ n ih => rw [prod_range_succ]; exact s.times ih (p n)

theorem weight {a b : α} {x y : ℝ} (p : R a x) (q : R b y) :
    R (Calc.weight a b) (Parameters.weight x y) :=
  s.ratio q (s.minus s.one (s.ratio (s.times q p) (s.minus s.one p)))

theorem varying {a : α} {x : ℝ} (p : R a x) (r : ℕ) :
    R (Calc.varying r a) (varyingRows x r) :=
  s.product _ _ (fun i => s.minus s.one
    (s.ratio s.one (s.plus (s.num r) (s.times (s.num i) p)))) r

theorem other {a : α} {y : ℝ} (p : R a y) (m : ℕ) :
    R (Calc.other m a) (varyingRank m y) :=
  s.product _ _ (fun i => s.minus s.one
    (s.ratio s.one (s.minus (s.num m) (s.times (s.plus (s.num i) s.one) p)))) (m-1)

theorem delta {a : α} {x : ℝ} (p : R a x) (r i : ℕ) :
    R (Calc.delta r a i) (quotient x r i) := by
  induction i with
  | zero => exact s.number 0
  | succ i ih =>
    have u := s.plus (s.num r) (s.times (s.num i) p)
    have h := s.ratio (s.num i) (s.times (s.minus u s.one) (s.minus u (s.times (s.num r) p)))
    exact s.plus ih (s.times (s.plus s.one (s.times (s.square p) ih)) h)

theorem output {a b c d t : α} {x y u v z : ℝ} (p : R a x) (q : R b y)
    (e : R c u) (f : R d v) (g : R t z) :
    Related R (Calc.output a b c d t) (form (join x y (pack x y u v z) (0,0,0))) := by
  have du := s.minus s.one (s.ratio (s.times e q) (s.minus s.one q))
  have dv := s.minus s.one (s.ratio (s.times f q) (s.minus s.one q))
  exact ⟨p,q,s.weight q e,s.weight q f,s.ratio
    (s.times (s.times (s.minus s.one (s.times p q)) p) g) (s.times du dv)⟩

theorem horizontal {a : α} {x : ℝ} (p : R a x) (r : ℕ) :
    Related R (Calc.horizontal r a) (form (lineX x r)) := by
  have d := s.varying p r
  have t := s.delta p r r
  exact s.output p (s.reci r) d (s.times d (s.plus s.one (s.times (s.square p) t))) (s.times d t)

theorem vertical {a : α} {y : ℝ} (p : R a y) (m : ℕ) :
    Related R (Calc.vertical m a) (form (lineY y m)) := by
  have b := s.weight p (s.other p (m+1))
  have B := s.weight p (s.other p m)
  exact ⟨s.reci m,p,b,B,s.times (s.minus B b) (s.minus (s.num m) p)⟩

end Sound

#print axioms Sound.delta
#print axioms Sound.output
#print axioms Sound.horizontal
#print axioms Sound.vertical
end Erdos1020.Slice.Traces.Pencil.Calc
