import Erdos1020General.SymbolFraction

/-! A fixed table of sixty strictly positive polynomial divisors. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- A polynomial which is strictly positive on the whole parameter range.
This includes the endpoint m = 2, r = 3. -/
structure Gate where
  p : P
  pos : ∀ s : Point, Wire.Safe s.toVars → 0 < P.eval s p

namespace Gate

def num (n : ℕ) (h : 0 < n := by decide) : Gate where
  p := P.literal n
  pos s _ := by rw [P.eval_literal]; exact_mod_cast h

def var (i : Code.Field) : Gate where
  p := P.variableAt i
  pos s h := by
    rw [P.eval_variableAt]
    cases i
    · exact lt_of_lt_of_le (by norm_num) h.hm
    · exact lt_of_lt_of_le (by norm_num) h.hr
    · exact h.b.1
    · exact h.B.1
    · exact h.bt.1
    exact h.Bt.1

def add (x y : Gate) : Gate where
  p := P.plus x.p y.p
  pos s h := by rw [P.eval_plus]; exact add_pos (x.pos s h) (y.pos s h)

def mul (x y : Gate) : Gate where
  p := P.mul x.p y.p
  pos s h := by rw [P.eval_mul]; exact mul_pos (x.pos s h) (y.pos s h)

def diff (x y : Gate) (p : ∀ s : Point, Wire.Safe s.toVars →
    P.eval s y.p < P.eval s x.p) : Gate where
  p := P.plus x.p (P.neg y.p)
  pos s h := by rw [P.eval_plus,P.eval_neg,← sub_eq_add_neg]; exact sub_pos.mpr (p s h)

def one := num 1
def two := num 2
def a := var .m
def t := var .r
def b := var .b
def B := var .B
def bt := var .bt
def Bt := var .Bt
def u := a.mul t
def up := a.add one
def mb := one.diff b (by intro s h; simpa [one,num,b,var,Code.Field.atVars] using h.b.2)
def mB := one.diff B (by intro s h; simpa [one,num,B,var,Code.Field.atVars] using h.B.2)
def mbt := one.diff bt (by intro s h; simpa [one,num,bt,var,Code.Field.atVars] using h.bt.2)
def mBt := one.diff Bt (by intro s h; simpa [one,num,Bt,var,Code.Field.atVars] using h.Bt.2)

def am := a.diff one (by
  intro s h; simp [a,one,num,var,Code.Field.atVars]; linarith [h.hm])
def tm := t.diff one (by
  intro s h; simp [t,one,num,var,Code.Field.atVars]; linarith [h.hr])
def tj := t.diff two (by
  intro s h; simp [t,two,num,var,Code.Field.atVars]; linarith [h.hr])

theorem mr (s : Point) (h : Wire.Safe s.toVars) : 6 ≤ s.m*s.r := by
  nlinarith [h.hm,h.hr]

def productCut (i : ℕ) (hi : 0 < i := by decide) (hi' : i ≤ 5 := by decide) : Gate :=
  u.diff (num i hi) (by
    intro s h; simp [u,mul,a,t,num,var,Code.Field.atVars]
    have w : (i : ℝ) ≤ 5 := by exact_mod_cast hi'
    linarith [mr s h])

def fullCut (i : ℕ) (hi : 0 < i := by decide) (hi' : i ≤ 8 := by decide) : Gate :=
  (up.mul t).diff (num i hi) (by
    intro s h; simp [up,add,one,mul,a,t,num,var,Code.Field.atVars]
    have w : (i : ℝ) ≤ 8 := by exact_mod_cast hi'
    linarith [mr s h,h.hr])

def tailCut (i : ℕ) (hi : 0 < i := by decide) (hi' : i ≤ 4 := by decide) : Gate :=
  ((a.mul tm).add t).diff (num i hi) (by
    intro s h; simp [tm,diff,add,one,mul,a,t,num,var,Code.Field.atVars]
    have w : (i : ℝ) ≤ 4 := by exact_mod_cast hi'
    nlinarith [h.hm,h.hr])

/-- The order helps align equal factors. The sign proof uses membership alone. -/
def choices : List Gate := [
  fullCut 8, fullCut 7, fullCut 6, fullCut 5, tailCut 4, fullCut 4, productCut 4,
  tailCut 3, fullCut 3, productCut 3, tj.add Bt, tj.add bt, tj.mul mbt,
  tj, tailCut 2, fullCut 2, productCut 2, tm.add B, tm.add b, tm, tailCut 1,
  fullCut 1, am, productCut 1, mBt, mB.mul mB, mB, mb, one.add (a.mul tj),
  one.add (a.mul tm), two, (fullCut 1).mul (fullCut 2), two.mul up,
  num 3, num 4, num 7, num 10, num 13, num 16, num 20, num 25, num 30,
  num 50, num 100, num 125, num 400, num 1000, bt, b, b.mul up, b.mul b,
  t.mul (productCut 1), t, t.mul b, a.mul tj, a.mul tm, a, u.mul (productCut 1), u,
  ((u.mul tm).mul up).mul (productCut 1)]

def bank : Bank := (choices.map Gate.p).toArray

theorem stable {s : Point} (h : Wire.Safe s.toVars) : Stable bank s := by
  intro j
  simp only [entry,bank,List.getElem?_toArray,List.getElem?_map]
  cases choices[j]? with
  | none => simp
  | some a => exact (a.pos s h).ne'

end Gate

#print axioms Gate.mr
#print axioms Gate.stable
end Erdos1020.Symbolic
