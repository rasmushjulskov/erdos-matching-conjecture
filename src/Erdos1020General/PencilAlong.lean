import Erdos1020General.PencilTable

/-! It suffices to check the matrix signs at the two ends of the line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

theorem upper_line (q : Inputs) : Line (fun z => (atScore q z).g) :=
  (Line.const _).add ((score_line q).left _)

theorem lower_line (q : Inputs) : Line (fun z => (atScore q z).h) :=
  ((Line.const 1).sub (score_line q)).left _

theorem offset_line (q : Inputs) : Line (fun z => (atScore q z).u) :=
  (((Line.const 1).sub (score_line q)).left _).div _

theorem theta_line (q : Inputs) : Line (fun z => (atScore q z).theta) :=
  (Line.const _).sub (lower_line q)

theorem SymLine.combine {f g : ℝ → Sym} (h : SymLine f) (k : SymLine g) (u v : ℝ) :
    SymLine (fun z => Sym.combine u (f z) v (g z)) :=
  ⟨(h.a.left _).add (k.a.left _), (h.b.left _).add (k.b.left _),
    (h.c.left _).add (k.c.left _)⟩

namespace ControlLine

variable {a : ℝ → Control} (h : ControlLine a) (q : Inputs)
include h

theorem Z : SymLine (fun z => (a z).Z (atScore q z)) where
  a := h.f.left (-2*q.b)
  b := (h.p.b.left (-(1-(atScore q 0).c))).sub
    (((h.w.add h.k).sub (h.j.left q.B)).div (1+(atScore q 0).c))
  c := h.p.c.left (-(1-(atScore q 0).c))

theorem lower : SymLine (fun z => (a z).mCost (atScore q z)) :=
  h.p.combine (h.Z q) ((atScore q 0).c-(atScore q 0).d) (-1)

theorem r0 : Line (fun z => (a z).r0 (atScore q z)) :=
  ((((h.Z q).b.add (h.f.left q.B)).add (h.g.left q.b))).sub
    ((h.beta.add (h.gamma.left ((atScore q 0).rho*q.b))).div 2)

theorem r1 : Line (fun z => (a z).r1 (atScore q z)) :=
  (h.g.left q.B).add (((h.gamma.left ((atScore q 0).rho*(1-q.B))).add (h.Z q).c).div 2)

theorem W : BlockLine (fun z => (a z).W (atScore q z)) where
  p := h.p
  i := h.t.sub (Line.const ((1+(atScore q 0).rho*q.B)/2))
  j := h.w.add (Line.const ((atScore q 0).rho*(1-q.B)*q.B/q.b/2))
  f := Line.const _
  g := Line.const _
  h := ⟨h.l,Line.const _,Line.const _⟩

theorem D0 : BlockLine (fun z => (a z).D0 (atScore q z)) where
  p := h.p
  i := h.t.add (Line.const ((atScore q 0).rho*(1-q.B)/2))
  j := h.w.sub (Line.const ((atScore q 0).rho*(1-q.B)^2/q.b/2))
  f := h.f
  g := h.g
  h := ⟨h.l,h.j.add ((offset_line q).div 2),h.cd⟩

theorem V : BlockLine (fun z => (a z).V (atScore q z)) where
  p := h.p
  i := h.t
  j := h.w
  f := h.r0 q
  g := h.r1 q
  h := ⟨h.l,h.k.add ((offset_line q).div 2),h.cv⟩

theorem eta : Line (fun z => (a z).eta (atScore q z)) :=
  ((((lower_line q).sub h.l).sub (h.p.a.left (1-(atScore q 0).c^2))).sub ((h.Z q).a.left (1+(atScore q 0).c))).sub
    ((h.t.sub (h.j.left q.b)).left 2)

theorem extend {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1) (l : (a 0).Valid (atScore q 0))
    (r : (a 1).Valid (atScore q 1)) : (a z).Valid (atScore q z) where
  P := h.p.pays u v l.P r.P
  lower := (h.lower q).pays u v l.lower r.lower
  shared x y t := ((h.W q).quad x y t 0).nonneg (l.shared x y t) (r.shared x y t) u v
  miss x y t := ((h.D0 q).quad x y t 1).nonneg (l.miss x y t) (r.miss x y t) u v
  extra x y t := ((h.V q).quad x y t 1).nonneg (l.extra x y t) (r.extra x y t) u v
  beta := h.beta.nonneg l.beta r.beta u v
  gamma := h.gamma.nonneg l.gamma r.gamma u v
  eta := (h.eta q).pos l.eta r.eta u v

end ControlLine

#print axioms ControlLine.Z
#print axioms ControlLine.W
#print axioms ControlLine.D0
#print axioms ControlLine.V
#print axioms ControlLine.eta
#print axioms ControlLine.extend
end Erdos1020.Slice.Traces.Pencil
