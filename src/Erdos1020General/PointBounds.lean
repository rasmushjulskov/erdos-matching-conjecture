import Erdos1020General.PointIncidence

/-! Upper and lower inclusion estimates for T. The upper estimate
retains the improvement coming from a missing lower row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem weight_room (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    (r:ℝ) ≤ lowWeight k r * n := by
  have q : (k:ℝ)*r ≤ n := by
    exact_mod_cast (show k*r ≤ n by rw [Nat.succ_mul] at pop; omega)
  have e : (1:ℝ)/k ≤ lowWeight k r := point_share hk hr
  have t := mul_le_mul e q (by positivity) (low_pos hk hr).le
  rwa [show (1:ℝ)/k*((k:ℝ)*r) = r by field_simp] at t

theorem site_test (k r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    site r (upperTest k r G H) i = upWeight k r * site r (ind G) i +
      lowWeight k r * site r (nested (r-1) H) i := by
  unfold site ip upperTest blend
  rw [EMC.Spec.add,scale,scale]

theorem Pair.site_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r*r+lowWeight k r)*mean (r-1) H ≤
      extensions n r * site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have w := weight_room hk hr pop
  have pos := extensions_pos hn.le
  have t := p.site_insert (by omega) hn.le i
  rw [div_le_div_iff₀ pos (by positivity)] at t
  have l := mul_le_mul_of_nonneg_left t (up_nonneg hk hr)
  have h : Probability (r-1) H := fun Y _ => p.range Y
  have z := (h.site_range ((Nat.sub_le r 1).trans hn.le) i).1
  rw [site_test,site_lift (by omega) hn.le]
  have e := mul_nonneg (sub_nonneg.mpr w) z
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  simp only [extensions,upWeight] at l c ⊢
  linarith only [l,e,congrArg (lowWeight k r * ·) c]

theorem Pair.site_upper (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    extensions n r * site r (upperTest k r G H) i ≤
      extensions n r * ((r:ℝ)/n) - lowWeight k r * (1-mean (r-1) H) := by
  have hn := (off_size hk hr pop).2.1
  have pos := extensions_pos hn.le
  have b := low_pos hk hr
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have g : Probability r (ind G) := fun X _ => ind_range G X
  have h := (f.site_range ((Nat.sub_le r 1).trans hn.le) i).2
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at h
  have a := mul_le_mul_of_nonneg_left (g.site_range hn.le i).2
    (mul_nonneg pos.le (up_nonneg hk hr))
  have z := mul_le_mul_of_nonneg_left h
    (mul_nonneg b.le (sub_nonneg.mpr (by exact_mod_cast hn.le : (r:ℝ) ≤ n)))
  rw [site_test,site_lift (by omega) hn.le]
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have q : ((r:ℝ)-1)/n*((n:ℝ)-r) + 1 = extensions n r * ((r:ℝ)/n) := by
    unfold extensions
    field_simp
    ring
  simp only [extensions,upWeight] at a q c ⊢
  linarith only [a,z,congrArg (lowWeight k r * ·) q,congrArg (lowWeight k r * ·) c]

theorem Pair.site_min (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    ((r:ℝ)/n)*(upWeight k r*mean (r-1) H) ≤ site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have e := p.site_lower hk hr pop i
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have h := f.mean_range.1
  have t : extensions n r ≤ (n:ℝ) := by
    rw [extensions]
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have b := mul_le_mul_of_nonneg_right t
    (mul_nonneg (by positivity : 0 ≤ (r:ℝ)/n) (mul_nonneg (up_nonneg hk hr) h))
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_assoc (n:ℝ),mul_div_cancel₀ _ nz.ne'] at b
  apply le_of_mul_le_mul_left _ (extensions_pos hn.le)
  linarith only [e,b,mul_nonneg (low_pos hk hr).le h]

#print axioms Pair.site_lower
#print axioms Pair.site_upper
#print axioms Pair.site_min
end Erdos1020.Slice
