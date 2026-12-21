import Erdos1020General.SectionRange

/-! Keep the deletion loss as a single shared scalar in all three moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def defect (r : ℕ) (H : Row n → ℝ) :=
  mean (r-1) H - ip r (nested (r-1) H) (nested (r-1) H)

theorem deletion (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    1-liftFactor n r = 1/(r:ℝ)*factor k r := by
  have large := Nat.mul_le_mul_right r hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have a : n-(r-1) = k*r := by rw [pop,Nat.succ_mul]; omega
  rw [liftFactor,a,(off_size hk (by omega) pop).1,Nat.cast_sub (by omega : 1 ≤ k*r),
    Nat.cast_mul,factor,R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp
  ring

def saving (k r : ℕ) (h : ℝ) := 1/(r:ℝ)*factor k r * upWeight (k+1) r * (1-h)

theorem defect_lower (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (p : OnLine (k+1) r G H) :
    (1-excess r G H)*saving k r (mean (r-1) H) ≤ defect r H := by
  have h := p.lift_square (off_size hk (by omega) pop).2.1.le
  rw [saving,← deletion hk hr pop,defect]
  rw [p.densities.2] at h ⊢
  linarith only [h]

theorem V_square (hr : 1 ≤ r) (hn : r ≤ n) (p : Pair k r G H) :
    cov r (gapField r G H) (gapField r G H) =
      excess r G H*(1-excess r G H)-defect r H := by
  have e : gapField r G H = blend r G H 1 (-1) := by
    funext X
    unfold gapField blend
    ring
  rw [cov,gap_mean hn,e,p.blend_square hr hn,defect,excess]
  ring

theorem T_square (hr : 1 ≤ r) (hn : r ≤ n) (p : OnLine (k+1) r G H) :
    let b := lowWeight (k+1) r
    let B := lowWeight k r
    let e := excess r G H
    cov r (upperTest k r G H) (upperTest k r G H) =
      (b*(1-b)+(B-b)^2*e)*(1-e) - B^2*defect r H := by
  dsimp only
  rw [cov,p.test_average hn,upperTest,p.blend_square hr hn,defect,p.densities.1,p.densities.2]
  unfold upWeight
  ring

theorem VT (hr : 1 ≤ r) (hn : r ≤ n) (p : OnLine (k+1) r G H) :
    cov r (upperTest k r G H) (gapField r G H) =
      lowWeight k r * defect r H -
        (lowWeight k r-lowWeight (k+1) r)*excess r G H*(1-excess r G H) := by
  have w : ip r (nested (r-1) H) (gapField r G H) = defect r H := by
    rw [defect,← lower_identity hn H]
    unfold ip dot mean
    rw [← avg_sub]
    refine avg_congr fun X hx => ?_
    have h := p.lift hr hx
    by_cases g : X ∈ G
    · rw [gapField,ind,ite_eq_left g]
      ring
    have e := le_antisymm (h.2.trans (show ind G X ≤ 0 by simp [ind,g])) h.1
    simp [gapField,e]
  have v := V_square hr hn p.toPair
  rw [cov,gap_mean hn] at v
  rw [cov,split_pair,w,p.test_average hn,gap_mean hn,upWeight]
  linarith only [congrArg (fun z => (1-lowWeight k r)*z) v]

#print axioms defect_lower
#print axioms V_square
#print axioms T_square
#print axioms VT
end Erdos1020.Slice.Ordered.Sections
