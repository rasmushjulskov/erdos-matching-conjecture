import Erdos1020General.CapsProgram
import Erdos1020General.PencilRect

/-! Evaluate the cap tests at points and on entire reciprocal strips and squares. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

variable {m r : ℕ}

def grid (m r : ℕ) := check Frac.pos false (Frac.grid m r)

theorem grid_valid (hm : 4 ≤ m) (hr : 3 ≤ r) (ok : grid m r = true) :
    Valid (exactInputs m r) false := by
  rw [← fixed_eq (by omega) hr]
  exact check_sound Frac.sound (fun _ _ h => h.positive) (Frac.grid_exact m r) ok

def accepted (p : Data (Strip 1)) :=
  @check _ (Jet.ops Ball.span 1) (fun u => (Jet.eval Ball.span 1 u).pos) false p

theorem strip_valid {p : Data (Strip 1)} {t : ℝ} {q : Inputs}
    (ht : |t| ≤ 1) (h : Related (Jet.captures Ball.Fits t 1) p (form q))
    (ok : accepted p = true) : Valid q false := by
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  exact check_sound (Jet.closed Ball.closed (Ball.span_fits ht) 1).toSound
    (pos := fun a => (Jet.eval Ball.span 1 a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits ht) w).strict) h ok

def stripX (r : ℕ) :=
  accepted (@horizontal _ (Jet.ops Ball.span 1) r (interval 0 1 48))

def stripY (m : ℕ) :=
  accepted (@vertical _ (Jet.ops Ball.span 1) m (interval 0 1 48))

theorem param (hm : 24 ≤ m) :
    ∃ t, |t| ≤ 1 ∧ reciprocal m = ((1:ℕ):ℝ)/(48:ℕ)+t*(1/(48:ℕ)) := by
  obtain ⟨a,b⟩ := lt24 hm
  refine ⟨48*reciprocal m-1, by rw [abs_le]; constructor <;> linarith,?_⟩
  norm_num
  ring

theorem x_valid (hm : 24 ≤ m) (hr : 3 ≤ r) (ok : stripX r = true) :
    Valid (exactInputs m r) false := by
  obtain ⟨t,ht,eq⟩ := param hm
  rw [← lineX_eq (by omega) hr,eq]
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  exact strip_valid ht ((Jet.closed Ball.closed (Ball.span_fits ht) 1).toSound.horizontal
    (interval_exact t 0 1 48) r) ok

theorem y_valid (hm : 4 ≤ m) (hr : 24 ≤ r) (ok : stripY m = true) :
    Valid (exactInputs m r) false := by
  obtain ⟨t,ht,eq⟩ := param hr
  rw [← lineY_eq (by omega : 2 ≤ m) (by omega : 3 ≤ r),eq]
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  exact strip_valid ht ((Jet.closed Ball.closed (Ball.span_fits ht) 1).toSound.vertical
    (interval_exact t 0 1 48) m) ok

def box :=
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  let _ : Arithmetic (Rect 1 1) := Jet.ops (outerUnit 1) 1
  check (fun a => (collapse 1 1 a).pos) true (rectData 0 0 1 48 1 48)

theorem box_valid (hm : 24 ≤ m) (hr : 24 ≤ r) (ok : box = true) :
    Valid (exactInputs m r) true := by
  obtain ⟨t,ht,p⟩ := param hm
  obtain ⟨v,hv,q⟩ := param hr
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  let _ : Arithmetic (Rect 1 1) := Jet.ops (outerUnit 1) 1
  have s := Jet.closed Ball.closed (Ball.span_fits hv) 1
  have a := (Jet.closed s (Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v 1) 1).toSound
  have x := xInterval_exact hv t 0 1 1 48
  have y := interval_exact v 0 1 48
  rw [← p] at x
  rw [← q] at y
  refine check_sound a (pos := fun a => (collapse 1 1 a).pos)
    (fun _ _ w => (collapse_exact ht hv w).strict) (p := rectData 0 0 1 48 1 48) ?_ ok
  exact a.corner hm hr x (Jet.exact_const s.toSound y t 1)
    (Jet.exact_const s.toSound (s.toSound.initial y 8) t 1)
    (fun z => Jet.exact_const s.toSound (s.toSound.coefficient y z) t 1)
    (fun u hu => Jet.exact_const s.toSound
      (Jet.exact_const Ball.closed.toSound (Ball.haze_fits u hu) v 1) t 1)

#print axioms grid_valid
#print axioms strip_valid
#print axioms x_valid
#print axioms y_valid
#print axioms box_valid
end Erdos1020.Slice.Traces.Pencil.Calc.Caps
