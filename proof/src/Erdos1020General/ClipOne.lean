import Erdos1020General.ChordFlux

/-! A sharp clipped upper-tail inequality for a centred draw with a one-sided bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Clip

variable {ι : Type*} {S : Finset ι} {q h x z v : ℝ} {n r : ℕ} {a : Fin n → ℝ}

def excess (q z : ℝ) := max (z-q) 0
def ramp (q z : ℝ) := (max z 0 - excess q z) / q

theorem ramp_nonneg (hq : 0 < q) (z : ℝ) : 0 ≤ ramp q z :=
  div_nonneg (sub_nonneg.mpr (max_le_max (sub_le_self _ hq.le) le_rfl)) hq.le

theorem ramp_le (hq : 0 < q) (z : ℝ) : ramp q z ≤ 1 := by
  rw [ramp,div_le_iff₀ hq,one_mul,sub_le_iff_le_add]
  exact max_le (by unfold excess; linarith [le_max_left (z-q) (0:ℝ)])
    (by unfold excess; linarith [le_max_right (z-q) (0:ℝ)])

def pay (q h z x : ℝ) :=
  (z-h)*x + min 1 (z/(q+h)) * ((x-q)*(x+h))

theorem majorant (hq : 0 < q) (hh : 0 ≤ h) (hz : 0 ≤ z) (hx : x ≤ q) :
    (x+h)*excess q (z+x) - h*max (z+x) 0 ≤ pay q h z x := by
  have pos : 0 < q+h := by positivity
  rcases le_total z (q+h) with lo|hi
  · have l : z/(q+h) ≤ 1 := (div_le_iff₀ pos).mpr (by simpa)
    have v := div_mul_cancel₀ z pos.ne'
    rw [pay,min_eq_right l]
    rcases le_total (z+x) q with e|e
    · rw [excess,max_eq_right (sub_nonpos.mpr e),mul_zero]
      have k := mul_nonneg (div_nonneg hz pos.le) (sq_nonneg (x+h))
      have w := mul_le_mul_of_nonneg_left (le_max_left (z+x) 0) hh
      linarith only [k,w,congrArg (fun u => u*(x+h)) v]
    rw [excess,max_eq_left (sub_nonneg.mpr e),max_eq_left (hq.le.trans e)]
    have w := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hx))
      (show 0 ≤ x+h by linarith)
    linarith only [w]
  have l : 1 ≤ z/(q+h) := (le_div_iff₀ pos).mpr (by simpa)
  rw [pay,min_eq_left l]
  rcases le_total (z+x) q with e|e
  · rw [excess,max_eq_right (sub_nonpos.mpr e),mul_zero]
    have w := mul_le_mul_of_nonneg_left (le_max_left (z+x) 0) hh
    have d := mul_nonneg_of_nonpos_of_nonpos (show x+h ≤ 0 by linarith) (sub_nonpos.mpr e)
    linarith only [w,d]
  rw [excess,max_eq_left (sub_nonneg.mpr e),max_eq_left (hq.le.trans e)]
  exact le_of_eq (by ring)

theorem one (s : S.Nonempty) (X : ι → ℝ) (hq : 0 < q) (up : ∀ i ∈ S, X i ≤ q)
    (center : avg S X = 0) (var : avg S (fun i => (X i)^2) = v) (z : ℝ) :
    avg S (fun i => X i * excess q (z+X i)) ≤
      v * avg S (fun i => ramp q (z+X i)) := by
  have nv : 0 ≤ v := by
    rw [← var,avg]; exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have nonneg : 0 ≤ avg S (fun i => ramp q (z+X i)) := by
    rw [avg]; exact div_nonneg (sum_nonneg fun _ _ => ramp_nonneg hq _) (by positivity)
  by_cases hz : 0 ≤ z
  · let h := v/q
    have hh := show 0 ≤ h from div_nonneg nv hq.le
    have hv : q*h = v := mul_div_cancel₀ v hq.ne'
    have zero : avg S (fun i => pay q h z (X i)) = 0 := by
      have ex : avg S (fun i => (X i-q)*(X i+h)) = 0 := by
        have eq : (fun i => (X i-q)*(X i+h)) =
            (fun i => (X i)^2 + (h-q)*X i - q*h) := by funext i; ring
        rw [eq,avg_sub,avg_add,avg_mul_left,center,var,avg_const s,hv]
        ring
      rw [show (fun i => pay q h z (X i)) =
        (fun i => (z-h)*X i + min 1 (z/(q+h))*((X i-q)*(X i+h))) from rfl,
        avg_add,avg_mul_left,avg_mul_left,ex,center]
      ring
    rw [← sub_nonpos,← avg_mul_left,← avg_sub,← zero]
    refine avg_mono fun i hi => ?_
    have w := majorant hq hh hz (up i hi)
    have e : v * ramp q (z+X i) = h * (max (z+X i) 0 - excess q (z+X i)) := by
      unfold h ramp; ring
    rw [e]
    linarith only [w]
  refine le_trans ?_ (mul_nonneg nv nonneg)
  rw [← avg_const s 0]
  refine avg_mono fun i hi => ?_
  rw [excess,max_eq_right (show z+X i-q ≤ 0 by linarith [up i hi]),mul_zero]

theorem square (s : S.Nonempty) (X : ι → ℝ) :
    (avg S X)^2 ≤ avg S (fun i => (X i)^2) := by
  have e : avg S (fun i => 2 * avg S X * X i - (avg S X)^2) ≤
      avg S (fun i => (X i)^2) :=
    avg_mono fun i _ => by nlinarith [sq_nonneg (X i - avg S X)]
  rw [avg_sub,avg_mul_left,avg_const s] at e
  linarith only [e]

#print axioms majorant
#print axioms one
#print axioms square
end Erdos1020.Slice.Clip
