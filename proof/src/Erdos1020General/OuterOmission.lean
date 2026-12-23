import Erdos1020General.OuterRange

/-! The disjoint operator from a j-set to a singleton controls the
cost of deleting a uniform mark. This also covers a fractional failure. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j : ℕ} {f : Row n → ℝ}

def cost (m j : ℕ) := (m:ℝ)^2 * (j:ℝ) / (((m:ℝ)-1)*((m:ℝ)-j))

theorem omit_variance (h : j < M.card) (f : Row n → ℝ) :
    let a := avg (layer j M) f
    (avg M fun i => (avg (layer j (M.erase i)) f - a)^2) ≤
      Slice.factor M.card j 1 1 * (avg (layer j M) fun X => (f X-a)^2) := by
  intro a
  let g X := f X - a
  have v : Van M j 1 g := Van.centered (by
    unfold g
    rw [avg_sub,avg_const (powersetCard_nonempty.mpr h.le)]
    exact sub_self _)
  have c := cross_bound (show j+1 ≤ M.card by omega) 1 g v
  rw [dot,dot,layer,powersetCard_one,K5M2.avg_map] at c
  simp only [sq]
  apply le_trans (le_of_eq ?_) c
  apply avg_congr
  intro i hi
  change _ = K j M g {i} * K j M g {i}
  have e : j ≤ (M.erase i).card := by rw [card_erase_of_mem hi]; omega
  rw [K,sdiff_singleton_eq_erase]
  unfold g
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr e)]

theorem cost_eq (hm : 2 ≤ m) (hj : j < m) :
    cost m j = (m:ℝ)^2 * Slice.factor m j 1 1 := by
  rw [cost,Slice.factor,ratio_one,ratio_one,Nat.cast_one,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_one,Nat.cast_sub hj.le,div_mul_div_comm]
  ring

theorem cost_ge (hm : 2 ≤ m) (hj : j < m) (hj' : 1 ≤ j) :
    1 ≤ cost m j := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj'
  have u : (2:ℝ) ≤ m := by exact_mod_cast hm
  have l : (j:ℝ) < m := by exact_mod_cast hj
  rw [cost,le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ)),
    mul_nonneg (sub_nonneg.mpr (by linarith : (1:ℝ) ≤ m)) (Nat.cast_nonneg (α := ℝ) j),u]

theorem omit_cost (hm : 2 ≤ M.card) (h : j < M.card) (hj : 1 ≤ j)
    (b : ∀ X ∈ layer j M, 0 ≤ f X ∧ f X ≤ 1) :
    let a := avg (layer j M) f
    a^2+(M.card:ℝ)^2*(avg M fun i => (avg (layer j (M.erase i)) f-a)^2) ≤
      cost M.card j * a := by
  intro a
  have e := mul_le_mul_of_nonneg_left (omit_variance h f) (sq_nonneg (M.card:ℝ))
  rw [← mul_assoc,← cost_eq hm h] at e
  have c := cost_ge hm h hj
  have d := e.trans (mul_le_mul_of_nonneg_left
    (upper_var (powersetCard_nonempty.mpr h.le) b) (zero_le_one.trans c))
  dsimp only [a] at *
  linarith only [d,mul_le_mul_of_nonneg_right c (sq_nonneg (avg (layer j M) f))]

def penaltyAt (M : Row n) (b : Fin n → ℝ) (u : ℝ) :=
  u^2+(M.card:ℝ)^2 * (avg M fun i => (b i-u)^2)

theorem block_cost (hm : 2 ≤ M.card) (h : j < M.card) (hj : 1 ≤ j)
    (b : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (X : Row n) :
    penaltyAt M (fun i => block s j (M.erase i) (fun Y => 1-f Y) X)
      (block s j M (fun Y => 1-f Y) X) ≤ cost M.card j * block s j M (fun Y => 1-f Y) X := by
  apply omit_cost hm h hj
  intro I _
  exact avg_range fun Y _ => ⟨sub_nonneg.mpr (b _).2,sub_le_self _ (b _).1⟩

#print axioms omit_variance
#print axioms cost_eq
#print axioms cost_ge
#print axioms omit_cost
#print axioms block_cost
end Erdos1020.Slice.Traces.Outer
