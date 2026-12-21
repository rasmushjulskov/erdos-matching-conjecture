import Erdos1020General.SectionAxes
import Erdos1020General.PencilRect

/-! A single nested interval calculation covers all matching sizes and
ranks from twenty-four onwards for the far comparison. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Parameters

def quarter (d e i j k l : ℕ) :=
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  runWide (fun a => (collapse (d+1) (e+1) a).pos) (rectData d e i j k l)

theorem quarter_valid {m r d e i j k l : ℕ} {t v : ℝ} (hm : 24 ≤ m) (hr : 24 ≤ r)
    (ht : |t| ≤ 1) (hv : |v| ≤ 1) (p : reciprocal m = (i:ℝ)/j+t*(1/j))
    (q : reciprocal r = (k:ℝ)/l+v*(1/l)) (ok : quarter d e i j k l = true) :
    Good (@wide ℝ reals (Traces.Pencil.Calc.form (exactInputs m r))) := by
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  have s := (Jet.closed Ball.closed (Ball.span_fits hv) (e+1))
  have a := (Jet.closed s (Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v (e+1))
    (d+1)).toSound
  have x := xInterval_exact hv t d (e+1) i j
  have y := interval_exact v e k l
  rw [← p] at x
  rw [← q] at y
  refine checked_wide a (pos := fun a => (collapse (d+1) (e+1) a).pos)
    (fun _ _ w => (collapse_exact ht hv w).strict) (p := rectData d e i j k l) ?_ ok
  exact a.corner hm hr x (Jet.exact_const s.toSound y t (d+1))
    (Jet.exact_const s.toSound (s.toSound.initial y 8) t (d+1))
    (fun z => Jet.exact_const s.toSound (s.toSound.coefficient y z) t (d+1))
    (fun r hr => Jet.exact_const s.toSound
      (Jet.exact_const Ball.closed.toSound (Ball.haze_fits r hr) v (e+1)) t (d+1))

set_option maxHeartbeats 6000000 in
theorem quarter_checked : quarter 0 0 1 48 1 48 = true := by decide +kernel

theorem limit_point {k : ℕ} (h : 24 ≤ k) :
    ∃ t : ℝ, |t| ≤ 1 ∧ reciprocal k = (↑(1:ℕ):ℝ)/↑(48:ℕ)+t*(1/↑(48:ℕ)) := by
  obtain ⟨x,y⟩ := lt24 h
  exact ⟨48*reciprocal k-1,by rw [abs_le]; constructor <;> linarith, by norm_num; ring⟩

theorem at_infinity {k r : ℕ} (hk : 24 ≤ k) (hr : 24 ≤ r) : Finish ((k+1)*r-1) k r := by
  obtain ⟨t,a,b⟩ := limit_point hk
  obtain ⟨v,c,d⟩ := limit_point hr
  exact finish_wide (by omega) (by omega) (quarter_valid hk hr a c b d quarter_checked)

#print axioms quarter_valid
#print axioms quarter_checked
#print axioms at_infinity
end Erdos1020.Slice.Ordered.Sections
