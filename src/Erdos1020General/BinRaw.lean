import Erdos1020General.BinPowers

/-! Reconstruction of local products for a successful deletion.
One branch draws a uniform mark. The other draws an exterior point
outside the exterior part of the lower row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s r : ℕ} {ι : Type*} [DecidableEq ι] {M T : Row n}

def restore (T : Row n) (s : ℕ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι)
    (u : ℕ → ℝ) (Y : Row n) :=
  ∑ a ∈ p.powerset, (power c (∑ l ∈ a, d l) T - power c (∑ l ∈ a, d l) Y
    + u (∑ l ∈ a, d l)) / (T.card-s:ℕ) * powers c d (p \ a) Y

def markInsert (M : Row n) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι)
    (h : ℕ) (Y : Row n) :=
  ∑ a ∈ p.powerset, power c (h + ∑ l ∈ a, d l) M / M.card * powers c d (p \ a) Y

theorem raw_one (hd : Disjoint M T) (s : ℕ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι)
    (h : ℕ) :
    withMark s M T (fun i X => c i^h * powers c d p X) =
      avg (layer (s-1) T) (markInsert M c d p h) := by
  rw [withMark,avg_swap]
  exact avg_congr fun X hx => mean_insert (hd.mono_right (mem_powersetCard.mp hx).1) c d p h

theorem lifted_zero (hr : 1 ≤ r) (ht : r ≤ T.card) (H : Row n → ℝ)
    (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg (layer r T) (fun X => nested (r-1) H X * powers c d p X) =
      avg (layer (r-1) T) (fun Y => H Y * restore T (r-1) c d p (fun _ => 0) Y) := by
  unfold nested
  simp only [← avg_mul_right]
  rw [inside_pair hr ht (fun X Y => H Y * powers c d p X)]
  refine avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [avg_mul_left,mean_unused sub,sz,restore]
  simp only [add_zero]

theorem lifted_one (hr : 2 ≤ r) (ht : r-1 ≤ T.card) (hd : Disjoint M T)
    (H : Row n → ℝ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) (h : ℕ) :
    withMark r M T (fun i X => nested (r-1) H X * (c i^h * powers c d p X)) =
      (1/(r:ℝ))*avg (layer (r-1) T) (fun Y => H Y * markInsert M c d p h Y) +
      (1-1/(r:ℝ))*withMark (r-1) M T (fun i Y =>
        H Y * (c i^h * restore T (r-1-1) c d p (fun k => c i^k) Y)) := by
  unfold nested
  simp only [← avg_mul_right]
  rw [single_pair hr ht hd (fun i X Y => H Y * (c i^h * powers c d p X))]
  congr 1
  · rw [avg_swap]
    congr 1
    refine avg_congr fun Y hy => ?_
    have a := hd.mono_right (mem_powersetCard.mp hy).1
    rw [avg_mul_left,mean_insert a]
    rfl
  congr 1
  refine avg_congr fun i hi => avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [avg_mul_left,avg_mul_left,mean_unused_mark sub (disjoint_left.mp hd hi),sz]
  rfl

theorem lifted_full (hr : 1 ≤ r) (hn : r ≤ n) (H : Row n → ℝ)
    (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    JointAvg r (fun X Y => H Y * powers c d p X) =
      mean (r-1) (fun Y => H Y * restore univ (r-1) c d p (fun _ => 0) Y) := by
  unfold JointAvg space
  simp only [avg_mul_right]
  exact lifted_zero hr (by simpa) H c d p

theorem deleted_full (hr : 1 ≤ r) (U : Row n → ℝ) (c : Fin n → ℝ) (d : ι → ℕ)
    (p : Finset ι) :
    JointAvg r (fun X Y => U X * powers c d p Y) =
      mean r (fun X => U X * ∑ a ∈ p.powerset,
        (-1:ℝ)^a.card * (power c (∑ l ∈ a, d l) X / r) * powers c d (p \ a) X) := by
  refine avg_congr fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  have t := mean_erase X c d p
  rw [avg,h] at t
  rw [avg_mul_left,delete_avg hr h,t]

#print axioms raw_one
#print axioms lifted_zero
#print axioms lifted_one
#print axioms lifted_full
#print axioms deleted_full
end Erdos1020.Slice.Traces
