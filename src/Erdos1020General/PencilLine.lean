import Erdos1020General.PencilStrip

/-! A reciprocal interval on the unit coordinate, split at its midpoint where necessary. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

def interval (d i j : ℕ) : Strip (d+1) :=
  ((Ball.one i).div (Ball.one j), Jet.const ((Ball.one 1).div (Ball.one j)) d)

def runX (d r i j : ℕ) :=
  jetCheck (d+1) (@horizontal _ (Jet.ops Ball.span (d+1)) r (interval d i j))

def runY (d m i j : ℕ) :=
  jetCheck (d+1) (@vertical _ (Jet.ops Ball.span (d+1)) m (interval d i j))

def xCheck (r : ℕ) :=
  if r = 3 ∨ 13 ≤ r then runX 2 r 1 96 && runX 2 r 3 96 else runX 2 r 1 48

def yCheck (m : ℕ) := runY 2 m 1 48

theorem interval_exact (t : ℝ) (d i j : ℕ) :
    Jet.captures Ball.Fits t (d+1) (interval d i j) ((i:ℝ)/j+t*(1/j)) :=
  Jet.cons ((Ball.one_fits i).divide (Ball.one_fits j) (fun _ => rfl))
    (Jet.exact_const Ball.closed.toSound
      ((show (Ball.one 1).Fits 1 by simpa using Ball.one_fits 1).divide (Ball.one_fits j)
        (fun _ => rfl)) t d)

theorem runX_valid {d r i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : runX d r i j = true) :
    Signs (lineX ((i:ℝ)/j+t*(1/j)) r) := by
  let _ : Arithmetic (Jet Ball (d+1)) := Jet.ops Ball.span (d+1)
  exact jet_valid h ((Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound.horizontal
      (interval_exact t d i j) r) ok

theorem runY_valid {d m i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : runY d m i j = true) :
    Signs (lineY ((i:ℝ)/j+t*(1/j)) m) := by
  let _ : Arithmetic (Jet Ball (d+1)) := Jet.ops Ball.span (d+1)
  exact jet_valid h ((Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound.vertical
      (interval_exact t d i j) m) ok

theorem lt24 {m : ℕ} (hm : 24 ≤ m) : 0 < reciprocal m ∧ reciprocal m ≤ 1/24 :=
  ⟨rec_pos (by omega),one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)⟩

theorem x_valid {m r : ℕ} (hm : 24 ≤ m) (hr : 3 ≤ r) (ok : xCheck r = true) :
    Signs (exactInputs m r) := by
  rw [← lineX_eq (by omega) hr]
  obtain ⟨x,y⟩ := lt24 hm
  unfold xCheck at ok
  split_ifs at ok
  · rw [Bool.and_eq_true] at ok
    rcases le_total (reciprocal m) (1/48) with u|u
    · convert runX_valid (t := 96*reciprocal m-1) (by rw [abs_le]; constructor <;> linarith)
        ok.1 using 2
      norm_num
      ring
    convert runX_valid (t := 96*reciprocal m-3) (by rw [abs_le]; constructor <;> linarith)
      ok.2 using 2
    norm_num
    ring
  convert runX_valid (t := 48*reciprocal m-1) (by rw [abs_le]; constructor <;> linarith)
    ok using 2
  norm_num
  ring

theorem y_valid {m r : ℕ} (hm : 2 ≤ m) (hr : 24 ≤ r) (ok : yCheck m = true) :
    Signs (exactInputs m r) := by
  rw [← lineY_eq hm (by omega)]
  obtain ⟨x,y⟩ := lt24 hr
  unfold yCheck at ok
  convert runY_valid (t := 48*reciprocal r-1) (by rw [abs_le]; constructor <;> linarith)
    ok using 2
  norm_num
  ring

#print axioms interval_exact
#print axioms runX_valid
#print axioms runY_valid
#print axioms x_valid
#print axioms y_valid
end Erdos1020.Slice.Traces.Pencil.Calc
