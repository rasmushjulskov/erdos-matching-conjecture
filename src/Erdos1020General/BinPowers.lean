import Erdos1020General.BinDelete

/-! Products of local powers under insertion and deletion. The factors
are indexed individually so repeated exponents keep their multiplicity. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n : ℕ} {ι : Type*} [DecidableEq ι] {X Y S T : Row n} {i : Fin n}

def power (c : Fin n → ℝ) (j : ℕ) (X : Row n) := ∑ x ∈ X, c x^j
def powers (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) (X : Row n) :=
  ∏ a ∈ p, power c (d a) X

theorem power_insert (h : i ∉ X) (c : Fin n → ℝ) (j : ℕ) :
    power c j (insert i X) = c i^j + power c j X := sum_insert h

theorem power_erase (h : i ∈ X) (c : Fin n → ℝ) (j : ℕ) :
    power c j (X.erase i) = -(c i^j) + power c j X := by
  rw [power,sum_erase_eq_sub h,power,sub_eq_neg_add]

theorem power_diff (h : Y ⊆ T) (c : Fin n → ℝ) (j : ℕ) :
    power c j (T \ Y) = power c j T - power c j Y :=
  eq_sub_of_add_eq (sum_sdiff h)

theorem powers_insert (h : i ∉ X) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    powers c d p (insert i X) =
      ∑ a ∈ p.powerset, c i^(∑ l ∈ a, d l) * powers c d (p \ a) X := by
  unfold powers
  simp_rw [power_insert h,prod_add (fun j => c i ^ d j),prod_pow_eq_pow_sum]

theorem powers_erase (h : i ∈ X) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    powers c d p (X.erase i) =
      ∑ a ∈ p.powerset, (-1:ℝ)^a.card * c i^(∑ l ∈ a, d l) * powers c d (p \ a) X := by
  unfold powers
  simp_rw [power_erase h,prod_add (fun j => -(c i ^ d j)),prod_neg,prod_pow_eq_pow_sum]

theorem mean_insert (hd : Disjoint S X) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) (j : ℕ) :
    avg S (fun i => c i^j * powers c d p (insert i X)) =
      ∑ a ∈ p.powerset, power c (j + ∑ l ∈ a, d l) S / S.card * powers c d (p \ a) X := by
  have e (i) (hi : i ∈ S) :
      c i^j * powers c d p (insert i X) =
      ∑ a ∈ p.powerset, c i^(j + ∑ l ∈ a, d l) * powers c d (p \ a) X := by
    rw [powers_insert (disjoint_left.mp hd hi),mul_sum]
    simp only [pow_add,mul_assoc]
  rw [avg_congr e, K5M2.avg_sum_fn S p.powerset
    (fun a i => c i^(j + ∑ l ∈ a, d l) * powers c d (p \ a) X)]
  exact sum_congr rfl fun a _ => avg_mul_right _ _ _

theorem mean_erase (X : Row n) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg X (fun i => powers c d p (X.erase i)) =
      ∑ a ∈ p.powerset, (-1:ℝ)^a.card * (power c (∑ l ∈ a, d l) X / X.card) *
        powers c d (p \ a) X := by
  rw [avg_congr (fun i hi => powers_erase hi c d p), K5M2.avg_sum_fn X p.powerset
    (fun a i => (-1:ℝ)^a.card * c i^(∑ l ∈ a, d l) * powers c d (p \ a) X)]
  refine sum_congr rfl fun a _ => ?_
  rw [avg_mul_right,avg_mul_left]
  rfl

theorem mean_unused (sub : Y ⊆ T) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg (T \ Y) (fun i => powers c d p (insert i Y)) =
      ∑ a ∈ p.powerset, (power c (∑ l ∈ a, d l) T - power c (∑ l ∈ a, d l) Y) /
        (T.card-Y.card:ℕ) * powers c d (p \ a) Y := by
  have h : Disjoint (T \ Y) Y := disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  simpa only [zero_add,pow_zero,one_mul,power_diff sub,card_sdiff_of_subset sub] using
    mean_insert h c d p 0

theorem mean_unused_mark (sub : Y ⊆ T) (off : i ∉ T)
    (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg (T \ Y) (fun j => powers c d p (insert j (insert i Y))) =
      ∑ a ∈ p.powerset, (power c (∑ l ∈ a, d l) T - power c (∑ l ∈ a, d l) (insert i Y)
        + c i^(∑ l ∈ a, d l)) / (T.card-Y.card:ℕ) * powers c d (p \ a) (insert i Y) := by
  have h : Disjoint (T \ Y) (insert i Y) := by
    refine disjoint_right.mpr fun j hj hj' => ?_
    rcases mem_insert.mp hj with rfl | hy
    · exact off (mem_sdiff.mp hj').1
    exact (mem_sdiff.mp hj').2 hy
  have u : i ∉ Y := fun v => off (sub v)
  have e := mean_insert h c d p 0
  simp only [zero_add,pow_zero,one_mul,power_diff sub,card_sdiff_of_subset sub] at e
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  rw [power_insert u]
  ring

#print axioms powers_insert
#print axioms powers_erase
#print axioms mean_insert
#print axioms mean_erase
#print axioms mean_unused
#print axioms mean_unused_mark
end Erdos1020.Slice.Traces
