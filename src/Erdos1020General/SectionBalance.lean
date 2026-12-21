import Erdos1020General.SectionCross

/-! Eliminate the disjoint self-product of the off section. The remaining
term has a favorable sign and can be kept for a sharper estimate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def theta (k r : ℕ) := (1-lowWeight k r * R r)/(1-1/(k:ℝ)*R r)
def beta (k r : ℕ) := lowWeight k r * R r + kept k r - 2*(1/(k:ℝ)*R r)*theta k r

theorem divisor (hk : 2 ≤ k) (r : ℕ) : 0 < 1-1/(k:ℝ)*R r := by
  have kp : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have le : R r ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.sub_le r 1) (Nat.cast_nonneg _)
  have lt : 1/(k:ℝ) < 1 := (div_lt_one (by linarith)).mpr kp
  exact sub_pos.mpr ((mul_le_of_le_one_right (by positivity) le).trans_lt lt)

theorem beta_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 ≤ beta k r := by
  have h := divisor hk r
  have b := low_pos hk hr
  have e : beta k r = (1-1/(k:ℝ)/lowWeight k r) *
      (1+R r*lowWeight k r*factor k r/(1-1/(k:ℝ)*R r)) := by
    unfold beta kept theta factor
    generalize 1/(k:ℝ) = x at h ⊢
    generalize eq : 1-x*R r = t at h ⊢
    field_simp
    rw [← eq]
    ring
  rw [e]
  have hr' : 0 ≤ R r := by unfold R; positivity
  have hf : 0 ≤ factor k r := by unfold factor; positivity
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one b).mpr (point_share hk hr))) (by positivity)

theorem eliminate {x B q W h g p a b : ℝ} (pos : 0 < 1-x*q)
    (first : (1+x*q)*h = g + x*q*p)
    (second : (1+x*q)*W = (1-x*q)*a + 2*(x*q)*b) :
    let A := 1-B
    let s := 1+x*q-x/B
    let t := (1-B*q)/(1-x*q)
    let d := B*q+s-2*(x*q)*t
    A*(g+s*p)-(1-B*q)*a-(B*q+s)*b =
      (1+x*q)*(A*h-t*W)+A*(1-x/B)*p-d*b := by
  dsimp only
  have l := congrArg (fun v => (1-B)*v) first
  have w := congrArg (fun v => ((1-B*q)/(1-x*q))*v) second
  rw [mul_add,← mul_assoc _ (1-x*q) a,div_mul_cancel₀ _ pos.ne'] at w
  linarith only [l,w]

theorem balance (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    let A := upWeight k r
    1/(k:ℝ) * (factor k r * (A*h - theta k r * ip r W (K r univ W)) +
      A*(1-1/(k:ℝ)/lowWeight k r)*lastMean r a H - beta k r*c01 r a H) ≤
    factor k r * (den n k r * ip r W (slack k r G H)) := by
  have h := full_lower hk hr pop ha ls p
  have e := eliminate (B := lowWeight k r) (divisor hk r)
    (split_avg a hk hr pop H) (joint_lower a hk hr pop H)
  dsimp only [upWeight,kept,factor] at h e
  rw [e] at h
  exact h

#print axioms beta_nonneg
#print axioms balance
end Erdos1020.Slice.Ordered.Sections
