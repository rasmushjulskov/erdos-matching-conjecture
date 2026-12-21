import Erdos1020General.ParamPowers

/-! Expansion about x=0, with j indexing the term of degree j+1. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def wave (r j : ℕ) :=
  (-1:ℝ)^(j+1+1) * powerMean r (j+1) * geo (reciprocal r) (j+1) / ((j:ℝ)+1)

def logPart (x : ℝ) (r n : ℕ) :=
  -(∑ j ∈ range (n+1), (reciprocal r)^j/((j:ℝ)+1)) +
  ∑ j ∈ range n, x^(j+1)*wave r j

def diffPart (x : ℝ) (r n : ℕ) :=
  ∑ j ∈ range n, x^j * wave r j * geo x (j+1)

def atIndex (x : ℝ) (r i : ℕ) := -(x * location r i)
def divided (x : ℝ) (r i : ℕ) := atIndex x r i * (1/(1-reciprocal r))

theorem log_term (hr : 2 ≤ r) (x : ℝ) (j : ℕ) :
    x^(j+1)*wave r j =
      ∑ i ∈ range r, ((atIndex x r i)^(j+1)/((j:ℝ)+1) -
        (divided x r i)^(j+1)/((j:ℝ)+1)) := by
  let y := reciprocal r
  let c := (-1:ℝ)^(j+1+1) * y * geo y (j+1) / ((j:ℝ)+1)
  have e (i : ℕ) :
      (atIndex x r i)^(j+1)/((j:ℝ)+1) - (divided x r i)^(j+1)/((j:ℝ)+1) =
        (x^(j+1)*c)*location r i^(j+1) := by
    rw [divided,mul_pow,geo_eq (rec_lt hr),atIndex,neg_eq_neg_one_mul,mul_pow,mul_pow]
    unfold c y
    ring
  simp only [e,← mul_sum,wave,powerMean]
  unfold c y
  ring

theorem log_terms (hr : 2 ≤ r) (x : ℝ) (n : ℕ) :
    logPart x r n = -(r:ℝ) * series (n+1) (reciprocal r) +
      ∑ i ∈ range r, (series n (atIndex x r i) - series n (divided x r i)) := by
  rw [logPart,series,mul_sum]
  congr 1
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ,reciprocal]
    field_simp
  simp only [log_term hr,series,← sum_sub_distrib]
  exact sum_comm

theorem diff_term (hx : x < 1) (j : ℕ) :
    (x/(1-x))^(j+1)-x^(j+1) = x^2 * (x^j * geo x (j+1)) := by
  rw [div_eq_mul_one_div,mul_pow,geo_eq hx]
  ring

theorem diff_terms (hx : x < 1) (r n : ℕ) :
    logPart (x/(1-x)) r n - logPart x r n = x^2*diffPart x r n := by
  rw [logPart,logPart,add_sub_add_left_eq_sub,← sum_sub_distrib,diffPart,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul,diff_term hx]
  ring

theorem log_factor (hr : 2 ≤ r) (hx : 0 ≤ x) (hi : i < r) :
    Real.log (1-1/((r:ℝ)+i*x)) =
      Real.log (1-reciprocal r) +
        (-Real.log (1-atIndex x r i) - -Real.log (1-divided x r i)) := by
  have p := sub_pos.mpr (rec_lt hr)
  have c := (location_bounds hi).1
  have a : 0 < 1-atIndex x r i := by
    rw [atIndex,sub_neg_eq_add]
    positivity
  have b : 0 < 1-divided x r i := by
    rw [divided,atIndex,neg_mul,sub_neg_eq_add]
    positivity
  have u : 1-1/((r:ℝ)+i*x) =
      (1-reciprocal r)*(1-divided x r i)/(1-atIndex x r i) := by
    rw [eq_div_iff a.ne',divided,atIndex,location]
    have pos : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
    unfold reciprocal at *
    field_simp
    ring
  rw [u,Real.log_div (mul_pos p b).ne' a.ne',Real.log_mul p.ne' b.ne']
  ring

#print axioms log_term
#print axioms log_terms
#print axioms diff_terms
#print axioms log_factor
end Erdos1020.Slice.Parameters
