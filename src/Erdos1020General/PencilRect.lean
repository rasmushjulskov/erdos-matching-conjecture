import Erdos1020General.PencilLine
import Erdos1020General.PencilCorner

/-! Nest the verified univariate arithmetic in both coordinate directions. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

abbrev Rect (d e : ℕ) := Jet (Strip e) d

def outerUnit (e : ℕ) : Strip e := Jet.const Ball.span e

def xInterval (d e i j : ℕ) : Rect (d+1) e :=
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  (Jet.const ((Ball.one i).div (Ball.one j)) e,
    Jet.const (Jet.const ((Ball.one 1).div (Ball.one j)) e) d)

def rectData (d e i j k l : ℕ) : Data (Rect (d+1) (e+1)) :=
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  let y := interval e k l
  let embed := fun a : Strip (e+1) => Jet.const a (d+1)
  cornerProgram (xInterval d (e+1) i j) (embed y) (embed (initial y 8))
    (fun z => embed (coefficient y z)) (embed (Jet.const Ball.haze (e+1)))

def collapse (d e : ℕ) (u : Rect d e) :=
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  Jet.eval Ball.span e (Jet.eval (outerUnit e) d u)

def runRect (d e i j k l : ℕ) :=
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  check (fun a => (collapse (d+1) (e+1) a).pos) (rectData d e i j k l)

abbrev Covers (t v : ℝ) (d e : ℕ) :=
  Jet.captures (Jet.captures Ball.Fits v e) t d

theorem xInterval_exact {v : ℝ} (hv : |v| ≤ 1) (t : ℝ) (d e i j : ℕ) :
    Covers t v (d+1) e (xInterval d e i j) ((i:ℝ)/j+t*(1/j)) := by
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  have s := Jet.closed Ball.closed (Ball.span_fits hv) e
  refine Jet.cons (Jet.exact_const Ball.closed.toSound
    ((Ball.one_fits i).divide (Ball.one_fits j) (fun _ => rfl)) v e) ?_
  exact Jet.exact_const s.toSound (Jet.exact_const Ball.closed.toSound
    ((show (Ball.one 1).Fits 1 by simpa using Ball.one_fits 1).divide (Ball.one_fits j)
      (fun _ => rfl)) v e) t d

theorem collapse_exact {t v x : ℝ} {d e : ℕ} {a : Rect d e}
    (ht : |t| ≤ 1) (hv : |v| ≤ 1) (h : Covers t v d e a x) :
    (collapse d e a).Fits x := by
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  have s := Jet.closed Ball.closed (Ball.span_fits hv) e
  have f := Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v e
  exact Jet.exact_eval Ball.closed.toSound (Ball.span_fits hv) (Jet.exact_eval s.toSound f h)

theorem rect_valid {m r d e i j k l : ℕ} {t v : ℝ} (hm : 24 ≤ m) (hr : 24 ≤ r)
    (ht : |t| ≤ 1) (hv : |v| ≤ 1) (p : reciprocal m = (i:ℝ)/j+t*(1/j))
    (q : reciprocal r = (k:ℝ)/l+v*(1/l)) (ok : runRect d e i j k l = true) :
    Signs (exactInputs m r) := by
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  have s := (Jet.closed Ball.closed (Ball.span_fits hv) (e+1))
  have a := (Jet.closed s (Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v (e+1))
    (d+1)).toSound
  have x := xInterval_exact hv t d (e+1) i j
  have y := interval_exact v e k l
  rw [← p] at x
  rw [← q] at y
  refine check_sound a (pos := fun a => (collapse (d+1) (e+1) a).pos)
    (fun _ _ w => (collapse_exact ht hv w).strict) (p := rectData d e i j k l) ?_ ok
  exact a.corner hm hr x (Jet.exact_const s.toSound y t (d+1))
    (Jet.exact_const s.toSound (s.toSound.initial y 8) t (d+1))
    (fun z => Jet.exact_const s.toSound (s.toSound.coefficient y z) t (d+1))
    (fun r hr => Jet.exact_const s.toSound
      (Jet.exact_const Ball.closed.toSound (Ball.haze_fits r hr) v (e+1)) t (d+1))

#print axioms xInterval_exact
#print axioms collapse_exact
#print axioms rect_valid
end Erdos1020.Slice.Traces.Pencil.Calc
