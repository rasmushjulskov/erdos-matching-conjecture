import Erdos1020General.ChordSandwich

/-! The density restriction at the clique. All analytic quantities
have been eliminated except e, h and the parameters k, r. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def cliqueTest (k r : ℕ) (e h : ℝ) :=
  let x := xParam k
  let y := 1/(r:ℝ)
  let a := upWeight (k+1) r
  let b := lowWeight (k+1) r
  let A := upWeight k r
  let B := lowWeight k r
  let d := B-b
  let mu := A + d*(1-e)
  (1-x*y)*(1+x)*A^2*e+B^2*(1-(1-y)*(1-x*y))*a*(1-h)+
    ((k-y)*mu-d*e)*d ≤ a*b

theorem lift_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    liftFactor n r = (1-1/(r:ℝ)) * (1-xParam k*(1/(r:ℝ))) := by
  have cap := (off_size hk hr pop).1
  have m : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have t : n-(r-1) = k*r := by
    have := (off_size hk hr pop).2.1
    omega
  rw [liftFactor,t,cap,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one,xParam]
  have pos : (0:ℝ) < r := by positivity
  have pos' : (0:ℝ) < k := by positivity
  field_simp

theorem div_rate (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (z : ℝ) :
    z / rate n r = ((k:ℝ)-1/(r:ℝ))*z := by
  rw [rate,(off_size hk hr pop).1,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
    (by positivity : k*r ≠ 0)),Nat.cast_mul,Nat.cast_one,div_div_eq_mul_div]
  have pos : (0:ℝ) < r := by positivity
  field_simp

theorem Obstruction.clique (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    cliqueTest k r (excess r G H) (mean (r-1) H) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1.le
  have z := (p.mixed_total hk hr pop ls).trans (p.total_upper hk hr pop)
  dsimp only [varLimit,mixBound] at z
  rw [lift_eq a t pop,div_rate a t pop,p.test_average hn,p.densities.2] at z
  have d := sub_pos.mpr (p.nontrivial (by omega) t).1
  dsimp only [cliqueTest]
  apply le_of_mul_le_mul_right _ d
  rw [p.densities.2]
  unfold upWeight at z ⊢
  linarith only [z]

theorem OnLine.energy_test (p : OnLine (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let e := excess r G H
    let d := lowWeight k r - lowWeight (k+1) r
    let mu := upWeight k r + d*(1-e)
    mixBound k r e + ((k:ℝ)-1/(r:ℝ))*mu*d*(1-e) ≤
      lowWeight (k+1) r^2 * energy k r G H + xParam k ^ 2/4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  obtain ⟨l,u⟩ := p.sandwich hk hr pop ls
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le] at u
  dsimp only
  linarith only [l,u]

#print axioms lift_eq
#print axioms Obstruction.clique
#print axioms OnLine.energy_test
end Erdos1020.Slice
