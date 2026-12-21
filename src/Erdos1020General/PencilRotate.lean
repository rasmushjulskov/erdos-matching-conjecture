import Erdos1020General.PencilPair

/-! Change from the two layers to the scaled upper score and their difference. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def actual (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Point where
  b := lowWeight (m+1) r
  B := lowWeight m r
  rho := rate n r
  c := lo r (n-r)
  d := hi r (n-r)
  ell := (1-1/(r:ℝ))*(1-xParam m*(1/(r:ℝ)))
  upper := target m r
  g := mean r (ind G)
  h := mean (r-1) H
  e := excess r G H
  u := avgSlack m r G H

def scaled (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  upperTest m r G H X / lowWeight (m+1) r

def record (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  spectra r (scaled m r G H) (gapField r G H)

def observe (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) : Obs :=
  ⟨scaled m r G H X, gapField r G H X, D r (scaled m r G H) X, D r (gapField r G H) X,
    lin (label m r G H) X⟩

theorem rotate (r : ℕ) (f g : Row n → ℝ) (s : Point) (b : 0 < s.b)
    (ff : cov r f f = s.g*(1-s.g)) (fg : cov r f g = s.h*(1-s.g))
    (gg : cov r g g ≤ s.ell*s.h*(1-s.h)) (x y : ℝ) :
    (covar r (fun X => (s.A*f X+s.B*g X)/s.b) (fun X => f X - g X)).quad x y ≤
       s.C.quad x y := by
  have u : (fun X => (s.A*f X+s.B*g X)/s.b) =
      fun X => s.A/s.b*f X + s.B/s.b*g X := by ext X; ring
  have v : (fun X => f X - g X) = fun X => 1*f X + (-1)*g X := by ext X; ring
  rw [u,v]
  simp only [covar,Sym.quad,Point.C,cov_mix,ff,fg]
  apply sub_nonneg.mp
  convert mul_nonneg (sub_nonneg.mpr gg) (sq_nonneg (s.B/s.b*x-y)) using 1
  field_simp
  ring

theorem actual_band (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let s := actual m r G H
    (record m r G H).Banded s.c s.d s.C := by
  have hm := p.hm
  have hr := p.hr
  exact pair_band p.hr p.room_all _ _ _ (rotate r (ind G) (nested (r-1) H)
    (actual m r G H) (low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r))
      (cov_self _ _) (p.cov_base o) (p.lift_bound o))

theorem scale_lin (r : ℕ) (f : Row n → ℝ) (b : ℝ) (X : Row n) :
    linPart r (fun Y => f Y / b) X = linPart r f X / b := by
  have e : (fun Y => f Y / b) = fun Y => b⁻¹ * f Y := by ext; ring
  rw [e,linPart,linPart,lin,lin,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff,mul_assoc b⁻¹,avg_mul_left]
  ring

theorem linear (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    linPart r (scaled m r G H) = lin (label m r G H) := by
  have hm := p.hm
  have hr := p.hr
  funext X
  unfold scaled
  rw [scale_lin,label_lin p.hm (by omega),mul_div_cancel_left₀ _
    (low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).ne']

theorem record_energy (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    (record m r G H).I.a = energy m r G H := by
  have h := p.hr
  simp only [record,spectra,linearGram,linear p,energy,variance_eq
    (show 1 ≤ r by omega) p.within (label_zero _ _ _ _),ip,dot,mean,sq]

#print axioms rotate
#print axioms actual_band
#print axioms scale_lin
#print axioms linear
#print axioms record_energy
end Erdos1020.Slice.Traces.Pencil
