import Erdos1020General.SectionVerdict

/-! The scalar tests as a finite list of disjunctions. The only choices
are the two possible sufficient conditions for each binary quadratic. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

structure Hint where
  w : ℕ
  gamma : ℕ
  t : ℕ
  dist : ℕ
  prod : ℕ

abbrev Tests (α : Type) := List (α × α)

section
variable {α : Type} [r : Arithmetic α]
open scoped Arithmetic
open Arithmetic

def Hint.read (h : Hint) : Advice α :=
  ⟨r.number h.w/100,r.number h.gamma/1000000,r.number h.t/1000,
    r.number h.dist/1000000,r.number h.prod/1000000⟩

def sign (x : α) := (x,x)

def ends (a : Factors α) (v : Advice α) (e : α) : Tests α :=
  let A := a.polar v e 0 0
  let B := a.polar v e 0 1 + a.polar v e 1 0
  let D := a.polar v e 1 1
  [sign A,sign D,(B,4*A*D-Arithmetic.square B)]

def costs (a : Factors α) (v : Advice α) (e : α) : Tests α :=
  [sign (a.lineMargin v e),sign (a.distMargin v e),sign (a.prodMargin v e)]

def tests (q : Data α) (h : Hint) : Tests α :=
  let v : Advice α := h.read
  let a := Factors.params q
  let k := 12/25
  [sign v.t,sign v.dist,sign v.prod,sign a.theta,sign (1-2*a.xi),
   sign a.C,sign (1-a.b-a.C),sign a.start,sign (k-a.start)] ++
  ends a v a.start ++ ends a v 1 ++
  [sign (-a.top v k),sign (-a.top v 1)] ++ costs a v a.start ++ costs a v k

end

def passes {α : Type} [Arithmetic α] (pos : α → Bool) (q : Data α) (h : Hint) :=
  decide (h.w ≤ 100) && (tests q h).all (fun t => pos t.1 || pos t.2)

noncomputable section
attribute [local instance] reals

def Good (x : Tests ℝ) := ∀ t ∈ x, 0 < t.1 ∨ 0 < t.2

theorem ends_ok {a : Factors ℝ} {v : Advice ℝ} {e : ℝ} (p : Good (ends a v e)) :
    End a v e := by
  let f := a.polar v e
  change Good [(f 0 0,f 0 0),(f 1 1,f 1 1),
    (f 0 1+f 1 0,4*f 0 0*f 1 1-(f 0 1+f 1 0)^2)] at p
  simp [Good] at p
  exact ⟨p.1,p.2.1,p.2.2⟩

theorem costs_ok {a : Factors ℝ} {v : Advice ℝ} {e : ℝ} (p : Good (costs a v e)) :
    Costs a v e := by simpa [Good,costs,sign,Costs] using p

theorem Good.both {x y : Tests ℝ} (p : Good (x++y)) : Good x ∧ Good y :=
  List.forall_mem_append.mp p

theorem tests_ok {q : Data ℝ} {h : Hint} (w : h.w ≤ 100) (p : Good (tests q h)) :
    Test (Factors.params q) h.read := by
  let v : Advice ℝ := h.read
  let a := Factors.params q
  have t := p.both
  have m := t.1.both
  have j := m.1.both
  have l := j.1.both
  have f := l.1.both
  have left := f.1
  have right := j.2
  change Good [(v.t,v.t),(v.dist,v.dist),(v.prod,v.prod),(a.theta,a.theta),
    (1-2*a.xi,1-2*a.xi),(a.C,a.C),(1-a.b-a.C,1-a.b-a.C),
    (a.start,a.start),(cut-a.start,cut-a.start)] at left
  change Good [(-a.top v cut,-a.top v cut),(-a.top v 1,-a.top v 1)] at right
  simp [Good] at left right
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉⟩ := left
  have eq : v.w = (h.w:ℝ)/100 := by
    change realNumber h.w/100 = _
    rw [realNumber_eq]
  refine ⟨?_,?_,p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,
    ends_ok f.2,ends_ok l.2,right.1,right.2,costs_ok m.2,costs_ok t.2⟩
  · change 0 ≤ v.w
    rw [eq]
    positivity
  · change v.w ≤ 1
    rw [eq,div_le_one (by norm_num : (0:ℝ) < 100)]
    exact_mod_cast w

end

#print axioms ends_ok
#print axioms costs_ok
#print axioms tests_ok
end Erdos1020.Slice.Ordered.Sections
