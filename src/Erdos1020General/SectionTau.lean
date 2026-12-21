import Erdos1020General.SectionQuad

/-! Convert the operator on the centered lower row to a covariance.
The factor on the square of the primed test simplifies to r/(kr-2). -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def tau (k r : ℕ) := (r:ℝ) / (k*r-2:ℕ)
def dropRate (n r : ℕ) := rate n r * R r

theorem tau_pos (hk : 2 ≤ k) (hr : 3 ≤ r) : 0 < tau k r :=
  div_pos (by exact_mod_cast (by omega : 0 < r))
    (by exact_mod_cast (by have := Nat.mul_le_mul_right r hk; omega : 0 < k*r-2))

theorem tau_eq (hk : 2 ≤ k) (hr : 3 ≤ r) : tau k r = (1/(k:ℝ))/gap2 k r := by
  have large := Nat.mul_le_mul_right r hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have lt : (2:ℝ) < k*(r:ℝ) := by exact_mod_cast (by omega : 2 < k*r)
  rw [tau,gap2,Nat.cast_sub (by omega : 2 ≤ k*r),Nat.cast_mul,Nat.cast_ofNat,
    show 1-2*(1/(k:ℝ))*(1/(r:ℝ)) = ((k:ℝ)*r-2)/(k*r:ℝ) by field_simp]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp

theorem drop_pos (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) : 0 < dropRate n r := by
  have h := rate_pos (by omega : 2 ≤ r) (off_size hk (by omega) pop).2.1
  have rt : (0:ℝ) < (r-1:ℕ) := by exact_mod_cast (by omega : 0 < r-1)
  unfold dropRate R
  positivity

theorem drop_eq (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ratio (r-1) ((ground a).card-(r-1)) 1 = dropRate n r := by
  rw [ratio_one,(sizes a hk hr pop).2.2,dropRate,rate,(off_size hk (by omega) pop).1,R]
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [mul_comm,div_mul_div_comm,mul_comm (r:ℝ),mul_div_mul_right _ _ rp.ne']

theorem sigma_tau (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    sigma2 k r = tau k r * dropRate n r := by
  rw [← sigma_eq a hk hr pop,Slice.factor,(sizes a hk hr pop).2.1,
    ← drop_eq a hk hr pop,ratio_one r, mul_comm, tau]
  rw [ratio_one,ratio_one,(sizes a hk hr pop).2.2]
  ring

theorem op_cov (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) :
    let S := ground a
    let l := shift f (avg (layer (r-1) S) f)
    dropRate n r * dot (layer (r-1) S) (op (r-1) S l) l = covGap S (r-1) (r-1) f f := by
  let S := ground a
  let l := shift f (avg (layer (r-1) S) f)
  have h : dot (layer (r-1) S) (K (r-1) S l) l = -covGap S (r-1) (r-1) f f :=
    residual_dot (sub_room a (off_size hk (by omega) pop).2.2) f f _
  change dropRate n r * dot _ (fun X => _ * K (r-1) S l X) l = _
  rw [scale,h,drop_eq a hk hr pop]
  have p := drop_pos hk hr pop
  field_simp
  rfl

#print axioms tau_eq
#print axioms sigma_tau
#print axioms op_cov
end Erdos1020.Slice.Ordered.Sections
