import Erdos1020General.SectionWide
import Erdos1020General.PencilLine

/-! For bounded rank use a horizontal strip all the way to infinite matching
size. Only eight additional vertical strips meet the corner. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Parameters

def axisX (d r i j : ℕ) :=
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  runWide (fun a => (Jet.eval Ball.span (d+1) a).pos)
    (Traces.Pencil.Calc.horizontal r (interval d i j))

def axisY (d m i j : ℕ) :=
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  runWide (fun a => (Jet.eval Ball.span (d+1) a).pos)
    (Traces.Pencil.Calc.vertical m (interval d i j))

theorem axisX_ok {d r i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : axisX d r i j = true) :
    @Good (@wide ℝ reals (Traces.Pencil.Calc.form (lineX ((i:ℝ)/j+t*(1/j)) r))) := by
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  have f := (Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound
  exact checked_wide f (pos := fun a => (Jet.eval Ball.span (d+1) a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits h) w).strict)
    (f.horizontal (interval_exact t d i j) r) ok

theorem axisY_ok {d k i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : axisY d k i j = true) :
    @Good (@wide ℝ reals (Traces.Pencil.Calc.form (lineY ((i:ℝ)/j+t*(1/j)) k))) := by
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  have f := (Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound
  exact checked_wide f (pos := fun a => (Jet.eval Ball.span (d+1) a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits h) w).strict)
    (f.vertical (interval_exact t d i j) k) ok

theorem dx {k r : ℕ} (hk : 16 ≤ k) (hr : 3 ≤ r) (ok : axisX 0 r 1 32 = true) :
    Finish ((k+1)*r-1) k r := by
  have x := rec_pos (by omega : 1 ≤ k)
  have y : reciprocal k ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  apply finish_wide (by omega) hr
  rw [← lineX_eq (by omega) hr]
  have f := axisX_ok (t := 32*reciprocal k-1) (by rw [abs_le]; constructor <;> linarith) ok
  rw [show (↑(1:ℕ):ℝ)/↑(32:ℕ)+(32*reciprocal k-1)*(1/↑(32:ℕ)) = reciprocal k
    by norm_num; ring] at f
  exact f

theorem dy {k r : ℕ} (hk : 16 ≤ k) (hr : 24 ≤ r) (ok : axisY 1 k 1 48 = true) :
    Finish ((k+1)*r-1) k r := by
  obtain ⟨x,y⟩ := lt24 hr
  apply finish_wide (by omega) (by omega)
  rw [← lineY_eq (by omega) (by omega)]
  have f := axisY_ok (t := 48*reciprocal r-1) (by rw [abs_le]; constructor <;> linarith) ok
  rw [show (↑(1:ℕ):ℝ)/↑(48:ℕ)+(48*reciprocal r-1)*(1/↑(48:ℕ)) = reciprocal r
    by norm_num; ring] at f
  exact f

#print axioms axisX_ok
#print axioms axisY_ok
#print axioms dx
#print axioms dy
end Erdos1020.Slice.Ordered.Sections
