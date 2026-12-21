import Erdos1020General.PencilObserve

/-! The boundary moment with no deleted-label term, on the whole score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem moment_hull (hr : 1 ≤ r) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (x : ℝ) : moment r H c U x =
      (1-x*(1/(r:ℝ)))*moment r H c U 0 + x*(1/(r:ℝ))*moment r H c U r := by
  rw [moment_affine _ _ _ _ x,moment_affine _ _ _ _ (r:ℝ)]
  field_simp
  ring

theorem no_deletion (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :
    moment r H c U 0 = mean r (fun X => nested (r-1) H X * lin c X * U X) := by
  simp only [moment,JointAvg,zero_mul,sub_zero,avg_mul_right,nested,mean]

variable (p : Frame m r M T)
include p

theorem small_boundary (o : Pair (m+1) r G H) (ls : LSStatement m r) :
    mean (r-1) H * energy m r G H ≤
      moment r H (label m r G H) (slack m r G H) 0 -
        rate n r * mixed m r G H H (label m r G H) := by
  have hr := p.hr
  have hm := p.hm
  have hr' : 2 ≤ r := by omega
  have b := o.ordered hr' p.within (up_nonneg hm hr') (low_pos hm hr').le
    (low_pos (by omega : 2 ≤ m+1) hr').le
  have nn := o.moment_nonneg (U := slack m r G H) (by omega : 1 ≤ r) b
    (fun X hx => (o.localizes hm hr' p.ground ls X hx).1)
  change 0 ≤ moment r H (label m r G H) (slack m r G H) r at nn
  have f := first_identity (G := G) (H := H) hm hr' p.ground
  dsimp only [FirstIdentity] at f
  rw [moment_hull (by omega : 1 ≤ r) H _ _ (1/(m:ℝ))] at f
  have x : 1/(m:ℝ) ≤ 1/2 := x_half hm
  have y : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have t := mul_le_mul x y (by positivity) (by norm_num)
  have w : 0 ≤ 1-1/(m:ℝ)-1/(m:ℝ)*(1/(r:ℝ)) := by linarith only [x,t]
  have u : 0 < 1-1/(m:ℝ)*(1/(r:ℝ)) := by linarith only [t]
  have rel := (div_eq_iff (rate_pos hr' p.within).ne').mp (inverse_rate hm hr' p.ground)
  have e := congrArg (fun z => z * mixed m r G H H (label m r G H)) rel
  apply le_of_mul_le_mul_left _ u
  unfold energy
  linarith only [e,f,mul_nonneg w nn]

theorem boundary_average (G : Family n) (H : Row n → ℝ) :
    mean r (fun X => (observe m r G H X).boundary (actual m r G H)) =
      moment r H (label m r G H) (slack m r G H) 0 -
        rate n r * mixed m r G H H (label m r G H) := by
  rw [no_deletion]
  simp only [Obs.boundary,restore_W p,restore_U p,restore_T p,restore_J p]
  unfold mixed ip dot mean
  rw [div_eq_mul_inv,← avg_mul_right,← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  simp only [actual,observe,Point.A,upWeight]
  ring

theorem actual_boundary (o : Pair (m+1) r G H) (ls : LSStatement m r) :
    (actual m r G H).h * (record m r G H).I.a ≤
      mean r (fun X => (observe m r G H X).boundary (actual m r G H)) := by
  rw [boundary_average p,record_energy p]
  exact small_boundary p o ls

theorem control_bound (o : Pair (m+1) r G H) (ls : LSStatement m r) (a : Control) (cap : ℝ)
    (v : a.Valid (actual m r G H)) (u : 0 < a.slack (actual m r G H) cap) :
    energy m r G H < cap := by
  rw [← record_energy p]
  have c := add_pos_of_pos_of_nonneg zero_lt_one (lo_nonneg r (n-r))
  exact (observes p G H).bound (positive_b p G H) c (allowed p G H o ls)
    (actual_boundary p o ls) (actual_band p o) v u

#print axioms moment_hull
#print axioms small_boundary
#print axioms boundary_average
#print axioms actual_boundary
#print axioms control_bound
end Erdos1020.Slice.Traces.Pencil
