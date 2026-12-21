import Erdos1020General.PencilSeries

/-! The two-variable program supplies both row weights and the scaled difference. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Finset Parameters
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

section code
open scoped Arithmetic
open Arithmetic

def cornerProgram (x y b : α) (f : ℕ → α) (e : α) :=
  let L := b+x*Calc.horner x f 0 8+e
  let h := Calc.horner x (fun j => f j*geometric x (j+1)) 0 8+e
  let d := Calc.nest L 0 18+e
  let z := square x*h
  let g := Calc.nest z 1 4+e
  output x y d (d*(1+z*g)) (d*h*g)

end code

namespace Sound
variable (s : Sound R) {m r : ℕ} {a b c d : α} {f : ℕ → α}
include s

theorem correct {x z : ℝ} (p : R a x) (q : ∀ t, |t| ≤ smallError → R d t)
    (bnd : |z-x| ≤ smallError) : R (A.plus a d) z := by
  simpa only [add_sub_cancel] using s.plus p (q _ bnd)

theorem corner (hm : 24 ≤ m) (hr : 24 ≤ r) (p : R a (reciprocal m)) (q : R b (reciprocal r))
    (base : R c (-(∑ i ∈ range 9, (reciprocal r)^i/((i:ℝ)+1))))
    (coef : ∀ i, R (f i) (coeff (reciprocal r) i))
    (err : ∀ t, |t| ≤ smallError → R d t) :
    Related R (cornerProgram a b c f d) (form (exactInputs m r)) := by
  have hr' : 23 ≤ r := by omega
  have pl := s.plus base (s.times p (s.horner p coef 0 8))
  have ph := s.horner p (fun j => s.times (coef j) (s.geometric p (j+1))) 0 8
  have l := s.correct pl err (show |logValue m r - L (reciprocal m) (reciprocal r) 8| ≤
      smallError by rw [L_eq (by omega)]; exact (log_tail hm hr' 8).trans short_tails.1)
  have h := s.correct ph err (show |deltaLog m r - H (reciprocal m) (reciprocal r) 8| ≤
      smallError by rw [H_eq (by omega)]; exact (diff_tail hm hr' 8).trans short_tails.2.1)
  have v := s.correct (s.nest l 0 18) err (short_exp (small_log hm hr))
  rw [restore_log hm hr'] at v
  have z := s.times (s.square p) h
  obtain ⟨g,eg,eq⟩ := rel_residual (change_small hm hr').le 5
  have gn := s.nest z 1 4
  rw [nest_rel] at gn
  have gp := s.correct gn err (eg.trans short_tails.2.2)
  have D := s.times v (s.plus s.one (s.times z gp))
  have u : failure (m+1) r * (1+change m r*g) = failure m r := by
    rw [← eq,restore_change hm hr']
  unfold change at u
  rw [u] at D
  have exactD : failure m r - failure (m+1) r =
      (reciprocal m)^2*(failure (m+1) r*deltaLog m r*g) := by linarith only [u]
  have result := s.output p q v D (s.times (s.times v h) gp)
  rw [pack_eq (by omega) (by omega) exactD] at result
  exact result

end Sound

def Ball.haze : Ball := ⟨0,0,36893488147419103232,true⟩

theorem Ball.haze_fits (t : ℝ) (h : |t| ≤ smallError) : Ball.haze.Fits t := by
  intro _
  simp only [haze,center,Nat.cast_zero,sub_zero,abs_mul,scale]
  unfold smallError at h
  norm_num
  linarith

#print axioms Sound.correct
#print axioms Sound.corner
#print axioms Ball.haze_fits
end Erdos1020.Slice.Traces.Pencil.Calc
