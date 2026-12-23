import Erdos1020General.PeakIndicators

/-! Split the global linear correlation across the two sections, keeping the term due to missing upper rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def response (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ip r (ind G) (linear m r G H)

def absent (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  lowWeight (m+1) r * (1-excess r G H)

theorem fraction_off (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    1-edgeOff r a G = (1+rate n r)*absent m r G H - rate n r*failure r a (ind G) := by
  rw [upper_mean a (by have := p.hr; omega) p.room_all,o.densities.1,absent,upWeight]
  change 1 - _ = _ - rate n r * (1-edgeOn r a G)
  ring

theorem on_response (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground a)) (part a (fun X => ind G X*linear m r G H X)) =
      shift m r G H a*(1-failure r a (ind G)) + onCov m r a G H := by
  have b (Y) (hy : Y ∈ layer (r-1) (ground a)) :
      part a (fun X => ind G X*linear m r G H X) Y =
      shift m r G H a*part a (ind G) Y + part a (ind G) Y * lin (free m r a G H) Y := by
    change part a (ind G) Y * part a (linear m r G H) Y = _
    rw [on_linear p G H hy]
    ring
  rw [avg_congr b,avg_add,avg_mul_left,failure,sub_sub_cancel]
  rfl

theorem off_response (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer r (ground a)) (fun X => ind G X*linear m r G H X) =
      offCov m r a G H - rate n r*shift m r G H a*edgeOff r a G := by
  have b (X) (hx : X ∈ layer r (ground a)) :
      ind G X*linear m r G H X =
      ind G X * lin (free m r a G H) X - rate n r*shift m r G H a*ind G X := by
    rw [off_linear p G H hx]
    ring
  rw [avg_congr b,avg_sub,avg_mul_left]
  rfl

theorem joint_response (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    offCov m r a G H =
      (1+rate n r)*(response m r G H -
        rate n r * shift m r G H a * (absent m r G H-failure r a (ind G))) -
        rate n r * onCov m r a G H := by
  have b := layer_split a (by have := p.hr; omega : 1 ≤ r) p.room_all
    (fun X => ind G X*linear m r G H X)
  rw [off_response p,on_response p] at b
  have d : mean r (fun X => ind G X*linear m r G H X) = response m r G H := rfl
  rw [d] at b
  linear_combination b - rate n r * shift m r G H a * fraction_off p o a

#print axioms fraction_off
#print axioms joint_response
end Erdos1020.Slice.Traces.Peak
