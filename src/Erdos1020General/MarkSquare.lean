import Erdos1020General.MarkSpread

/-! The covariance test for power sums is the Gram matrix of
two-by-two minors. It is valid also when the first column vanishes. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n : ℕ} {S : Row n} {c : Fin n → ℝ} {w : ℝ} {ι : Type*} [Fintype ι]

def minor (c u : Fin n → ℝ) (i j : Fin n) := c i*u j - c j*u i

theorem minor_pair (c u v : Fin n → ℝ) (S : Row n) :
    ∑ i ∈ S, ∑ j ∈ S, minor c u i j * minor c v i j =
      2*((∑ i ∈ S, c i^2)*(∑ j ∈ S, u j*v j) -
        (∑ i ∈ S, c i*u i)*(∑ j ∈ S, c j*v j)) := by
  have e (i j : Fin n) : minor c u i j * minor c v i j =
      c i^2*(u j*v j) + u i*v i*c j^2 - c i*u i*(c j*v j) - c i*v i*(c j*u j) := by
    unfold minor
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

theorem minor_gram (S : Row n) (c : Fin n → ℝ) (u : ι → Fin n → ℝ) :
    Positive (fun a b =>
      (∑ i ∈ S, c i^2)*(∑ i ∈ S, u a i*u b i) -
      (∑ i ∈ S, c i*u a i)*(∑ i ∈ S, c i*u b i)) := by
  have v := Positive.sum S (fun i a b => ∑ j ∈ S, minor c (u a) i j*minor c (u b) i j)
    (fun i _ => Positive.sum S (fun j a b => minor c (u a) i j*minor c (u b) i j)
      (fun j _ => Positive.outer (fun a => minor c (u a) i j)))
  have h := v.smul (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [minor_pair,← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_mul] using h

theorem pow_cov (w : ℝ) (S : Row n) (c : Fin n → ℝ) (d : ι → ℕ) :
    Positive (fun i j => powMass w S c 2*powMass w S c (d i+d j) -
      powMass w S c (d i+1)*powMass w S c (d j+1)) := by
  have h := (minor_gram S c (fun i x => c x^d i)).smul (sq_nonneg w)
  refine Eq.mp (congrArg Positive ?_) h
  ext i j
  simp only [powMass,pow_add,pow_one,mul_comm (c _) (_ ^ d _)]
  ring

def conditionalPower (M : Row n) (c : Fin n → ℝ) (d : ℕ) (b : Bool) (x : Fin n) :=
  if b = true then atLabel x M * c x^d else c x^d

theorem condition_gram (hw : 0 ≤ w) (M : Row n) (c : Fin n → ℝ) (d : ι → ℕ) (b : ι → Bool) :
    Positive (fun i j => powMass w (if b i || b j then M else univ) c (d i+d j)) := by
  have h := label_gram (S := univ) (w := fun _ => w) (fun _ _ => hw)
    (fun i => conditionalPower M c (d i) (b i))
  refine Eq.mp (congrArg Positive ?_) h
  ext i j
  cases p : b i <;> cases q : b j <;>
    simp [labelGram,powMass,conditionalPower,atLabel,p,q,pow_add,ite_mul,mul_ite,
      ← mul_sum]

#print axioms minor_gram
#print axioms pow_cov
#print axioms condition_gram
end Erdos1020.Slice.Traces
