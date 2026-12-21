import Erdos1020General.SampleFields

/-! A direct comparison with replacement via a single duplicate.
Deleting i and duplicating j is paired with the reverse change. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s : ℕ} {S X : Row n} {c : Fin n → ℝ} {φ : ℝ → ℝ} {pos : Prop}

/-- Only the midpoint needs to be nonnegative for the third power. -/
def Mid (pos : Prop) (φ : ℝ → ℝ) : Prop :=
  ∀ x t, (pos → 0 ≤ x) → 2*φ x ≤ φ (x-t)+φ (x+t)

theorem Mid.shift (h : Mid pos φ) {a : ℝ} (ha : pos → 0 ≤ a) : Mid pos (fun x => φ (a+x)) := by
  intro x t hx
  simpa only [add_sub_assoc,add_assoc] using h (a+x) t (fun p => add_nonneg (ha p) (hx p))

theorem duplicate_sum (h : Mid pos φ) (hc : pos → ∀ i ∈ X, 0 ≤ c i) :
    (∑ i ∈ X, ∑ _j ∈ X.erase i, φ (lin c X)) ≤
      ∑ i ∈ X, ∑ j ∈ X.erase i, φ (c j+lin c (X.erase i)) := by
  let f (i j : Fin n) := φ (c j + lin c (X.erase i))
  have e : (∑ i ∈ X, ∑ j ∈ X.erase i, f j i) = ∑ i ∈ X, ∑ j ∈ X.erase i, f i j := by
    refine sum_comm' ?_
    intro i j
    simp only [mem_erase]
    constructor
    · exact fun a => ⟨⟨a.2.1.symm,a.1⟩,a.2.2⟩
    exact fun a => ⟨a.1.2,a.1.1.symm,a.2⟩
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  change _ ≤ 2 * ∑ i ∈ X, ∑ j ∈ X.erase i, f i j
  rw [two_mul (∑ i ∈ X, ∑ j ∈ X.erase i, f i j),← e] -- rewrite both equal summands below
  conv_rhs => lhs; rw [e]
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := (mem_erase.mp hj).2
  have t := h (lin c X) (c i-c j) (fun u => sum_nonneg (hc u))
  have v : f i j = φ (lin c X-(c i-c j)) := by
    unfold f lin
    rw [sum_erase_eq_sub hi]
    congr 1
    ring
  have w : f j i = φ (lin c X+(c i-c j)) := by
    unfold f lin
    rw [sum_erase_eq_sub hj']
    congr 1
    ring
  rw [v,w]
  exact t

theorem duplicate_row (hs : 1 ≤ s) (sz : X.card = s)
    (h : Mid pos φ) (hc : pos → ∀ i ∈ X, 0 ≤ c i) :
    ((s-1:ℕ):ℝ)*φ (lin c X) ≤
      avg (layer (s-1) X) (fun Y => ∑ j ∈ Y, φ (c j+lin c Y)) := by
  have e : (∑ i ∈ X, ∑ _j ∈ X.erase i, φ (lin c X)) =
      (s:ℝ) * (((s-1:ℕ):ℝ)*φ (lin c X)) := by
    have q (i) (hi : i ∈ X) :
        (∑ _j ∈ X.erase i, φ (lin c X)) = ((s-1:ℕ):ℝ)*φ (lin c X) := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,sz]
    rw [sum_congr rfl q,sum_const,nsmul_eq_mul,sz]
  rw [delete_avg hs sz,le_div_iff₀ (by positivity),mul_comm,← e]
  exact duplicate_sum h hc

theorem duplicate_mean (hs : 1 ≤ s) (ht : s ≤ S.card)
    (h : Mid pos φ) (hc : pos → ∀ i ∈ S, 0 ≤ c i) :
    ((s-1:ℕ):ℝ)*avg (layer s S) (fun X => φ (lin c X)) ≤
      avg (layer (s-1) S) (fun Y => ∑ j ∈ Y, φ (c j+lin c Y)) := by
  rw [← K5M2.avg_faces (Nat.sub_le s 1) ht,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  exact duplicate_row hs sz h (fun u i hi => hc u i (sub hi))

#print axioms Mid.shift
#print axioms duplicate_sum
#print axioms duplicate_row
#print axioms duplicate_mean
end Erdos1020.Slice.Traces.Draw
