import Erdos1020General.PencilAlong

/-! The covariance is quadratic, hence the final scalar expression is cubic. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

structure SymQuad (f : ℝ → Sym) : Prop where
  a : Quad (fun z => (f z).a)
  b : Quad (fun z => (f z).b)
  c : Quad (fun z => (f z).c)

theorem SymLine.product {f g : ℝ → Sym} (h : SymLine f) (p : SymQuad g) :
    Cubic (fun z => (f z).charge (g z)) :=
  ((h.a.times p.a).add ((h.b.left 2).times p.b)).add (h.c.times p.c)

theorem cov_quad (q : Inputs) : SymQuad (fun z => (atScore q z).C) := by
  have g := upper_line q
  have h := lower_line q
  have a := (Line.const 1).sub g
  have f := g.mul a
  have t := h.mul a
  have w := (h.left (atScore q 0).ell).mul ((Line.const 1).sub h)
  let A := 1-q.B
  exact ⟨(((f.left (A^2)).add (t.left (2*A*q.B))).add (w.left (q.B^2))).div (q.b^2),
    (((f.sub t).left A).add ((t.sub w).left q.B)).div q.b,(f.sub (t.left 2)).add w⟩

namespace ControlLine
variable {a : ℝ → Control} (h : ControlLine a) (q : Inputs)
include h

theorem fixed : Cubic (fun z => (a z).fixed (atScore q z)) := by
  have g := (Line.const 1).sub (upper_line q)
  have e := score_line q
  exact ((((g.mul h.cd).add (e.mul h.cv)).cubic.add
    ((h.beta.mul (offset_line q)).times e))).add ((h.gamma.mul (theta_line q)).times e)

theorem cost :
    SymLine (fun z => Spectra.returnC (atScore q z).c (a z).p ((a z).Z (atScore q z))) :=
  h.p.combine (h.Z q) ((atScore q 0).c^2) (-(atScore q 0).c)

theorem psi : Cubic (fun z => (a z).psi (atScore q z)) :=
  ((h.cost q).product (cov_quad q)).add (h.fixed q)

theorem slack : Cubic (fun z => (a z).slack (atScore q z) (cap q)) :=
  ((h.eta q).left (cap q)).quad.cubic.sub (h.psi q)
end ControlLine

def priceTest (q : Inputs) (z : ℝ) := (table q z).slack (atScore q z) (cap q)

structure Signs (q : Inputs) : Prop where
  lo : (table q 0).Strict (atScore q 0)
  hi : (table q 1).Strict (atScore q 1)
  gap : passes (priceTest q 0) (priceTest q (1/3)) (priceTest q (2/3)) (priceTest q 1)

theorem Signs.valid {q : Inputs} (w : Signs q) {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1) :
    (table q z).Valid (atScore q z) ∧ 0 < priceTest q z :=
  ⟨(table_line q).extend q u v w.lo.valid w.hi.valid,
    ((table_line q).slack q).pos u v w.gap⟩

theorem verified_point (p : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r)
    (w : Signs (exactInputs m r)) :
    energy m r G H < 11/10 * (coordinates (m+1) r G H).vStar := by
  obtain ⟨z,u,v,t⟩ := along_eq p o
  have l := w.valid u v
  unfold priceTest at l
  rw [atScore_eq p o t] at l
  rw [star_eq p]
  exact control_bound p o.toPair ls _ _ l.1 l.2

def AllSigns := ∀ m r, 2 ≤ m → 3 ≤ r → Signs (exactInputs m r)

theorem AllSigns.threshold (w : AllSigns) : Threshold := by
  intro n m r M T G H p o ls
  exact verified_point p o ls (w m r p.hm p.hr)

#print axioms cov_quad
#print axioms ControlLine.slack
#print axioms Signs.valid
#print axioms verified_point
#print axioms AllSigns.threshold
end Erdos1020.Slice.Traces.Pencil
