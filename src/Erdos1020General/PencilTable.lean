import Erdos1020General.PencilStar
import Erdos1020General.PencilCubic

/-! Sixty integer parameters give affine controls on the entire score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

def entry (q : Inputs) (z a b c d : ℝ) :=
  (a+2*q.x*b+3*q.y*c+along q z*d)/2000

def rangeEntry (q : Inputs) (z a b c u v w : ℝ) :=
  let lo := (a+2*q.x*b+3*q.y*c)/2000
  let hi := (u+2*q.x*v+3*q.y*w)/2000
  lo+z*(hi-lo)

def table (q : Inputs) (z : ℝ) : Control where
  l := entry q z 735 202 (-1105) 6284
  t := entry q z 271 173 1078 (-6365)
  w := entry q z (-105) (-146) 323 (-338)
  p := ⟨entry q z 726 (-18) (-980) 6446,
    entry q z 115 (-240) (-245) 334,entry q z 133 636 68 (-90)⟩
  j := entry q z 1344 730 (-2) (-52)
  k := entry q z 125 (-124) (-206) 119
  f := entry q z 1349 230 100 330
  g := entry q z 25 (-741) 116 (-10)
  beta := entry q z 1779 1114 219 317
  gamma := entry q z 1 2735 0 0
  cd := rangeEntry q z 3627 194 245 4411 821 131
  cv := rangeEntry q z 37 264 (-22) 10 382 1

structure SymLine (p : ℝ → Sym) : Prop where
  a : Line (fun z => (p z).a)
  b : Line (fun z => (p z).b)
  c : Line (fun z => (p z).c)

structure BlockLine (b : ℝ → Block) : Prop where
  p : SymLine (fun z => (b z).p)
  i : Line (fun z => (b z).i)
  j : Line (fun z => (b z).j)
  f : Line (fun z => (b z).f)
  g : Line (fun z => (b z).g)
  h : SymLine (fun z => (b z).h)

structure ControlLine (a : ℝ → Control) : Prop where
  l : Line (fun z => (a z).l)
  t : Line (fun z => (a z).t)
  w : Line (fun z => (a z).w)
  p : SymLine (fun z => (a z).p)
  j : Line (fun z => (a z).j)
  k : Line (fun z => (a z).k)
  f : Line (fun z => (a z).f)
  g : Line (fun z => (a z).g)
  beta : Line (fun z => (a z).beta)
  gamma : Line (fun z => (a z).gamma)
  cd : Line (fun z => (a z).cd)
  cv : Line (fun z => (a z).cv)

theorem score_line (q : Inputs) : Line (along q) :=
  (Line.const _).add (Line.coord.left _)

theorem entry_line (q : Inputs) (a b c d : ℝ) : Line (fun z => entry q z a b c d) :=
  ((Line.const _).add ((score_line q).right d)).div _

theorem range_line (q : Inputs) (a b c u v w : ℝ) :
    Line (fun z => rangeEntry q z a b c u v w) :=
  (Line.const _).add (Line.coord.right _)

theorem table_line (q : Inputs) : ControlLine (table q) := by
  constructor
  all_goals simp only [table]
  all_goals first | apply entry_line | apply range_line | constructor <;> apply entry_line

theorem SymLine.charge {p : ℝ → Sym} (h : SymLine p) (b : Sym) :
    Line (fun z => (p z).charge b) :=
  ((h.a.right _).add ((h.b.left 2).right _)).add (h.c.right _)

theorem SymLine.quad {p : ℝ → Sym} (h : SymLine p) (x y : ℝ) :
    Line (fun z => (p z).quad x y) :=
  ((h.a.right _).add (((h.b.left 2).right x).right y)).add (h.c.right _)

theorem BlockLine.quad {b : ℝ → Block} (h : BlockLine b) (x y l u : ℝ) :
    Line (fun z => (b z).quad x y l u) :=
  ((h.p.quad x y).add (((((h.i.right x).add (h.j.right y)).right l).add
    (((h.f.right x).add (h.g.right y)).right u)).left 2)).add (h.h.quad l u)

theorem SymLine.pays {p : ℝ → Sym} (h : SymLine p) {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1)
    (a : (p 0).Pays) (b : (p 1).Pays) : (p z).Pays :=
  fun t e => (h.charge t).nonneg (a t e) (b t e) u v

#print axioms entry_line
#print axioms range_line
#print axioms table_line
#print axioms BlockLine.quad
#print axioms SymLine.pays
end Erdos1020.Slice.Traces.Pencil
