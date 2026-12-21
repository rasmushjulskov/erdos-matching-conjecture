import Erdos1020General.DrawIndependent

/-! The one-block recurrence for absolute moment bounds. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

variable {C W : ℝ} {D : ℕ} {P A : ℕ → ℝ}

structure Recurrence (P A : ℕ → ℝ) (D : ℕ) : Prop where
  start : A 0 = 1
  nonneg : ∀ j ≤ D, 0 ≤ A j
  next : ∀ j < D, ∑ k ∈ range (j+1), (j.choose k:ℝ) * P (k+1) * A (j-k) ≤ A (j+1)

theorem Recurrence.bound (h : Recurrence P A D) (hne : S.Nonempty)
    (hp : ∀ j, |(r:ℝ) * avg S (fun i => c i^(j+1))| ≤ P (j+1))
    (hs : s ≤ r) (hd : d ≤ D) : |moment S c s d| ≤ A d := by
  induction s generalizing d with
  | zero =>
    cases d with
    | zero => simp [moment,independent,h.start]
    | succ d => simpa [moment,independent] using h.nonneg _ hd
  | succ k ih =>
    cases d with
    | zero => simp [moment,h.start,independent.constant hne]
    | succ d =>
      rw [moment.step]
      refine le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum ?_).trans (h.next _ hd))
      intro j hj
      have u : (k:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast hs
      have a : |((k:ℝ)+1)*avg S (fun i => c i^(j+1))| ≤ P (j+1) := by
        refine le_trans ?_ (hp j)
        rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1),
          abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
        exact mul_le_mul_of_nonneg_right u (abs_nonneg _)
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d.choose j : ℝ))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) (ih (by omega) (by omega))
        (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans a))

theorem abs_average {α : Type*} (S : Finset α) (f : α → ℝ) :
    |avg S f| ≤ avg S (fun i => |f i|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (by positivity : 0 ≤ (S.card:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem point_power {x : ℝ} (h : |x| ≤ C) (hd : 2 ≤ d) :
    |x^d| ≤ x^2 * C^(d-2) := by
  have a : |x|^d = |x|^2 * |x|^(d-2) := by rw [← pow_add,Nat.add_sub_of_le hd]
  rw [abs_pow,a,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (sq_nonneg _)

theorem population_power (hc : ∀ i ∈ S, |c i| ≤ C) (hC : 0 ≤ C)
    (hw : (r:ℝ)*avg S (fun i => c i^2) ≤ W) (hd : 2 ≤ d) :
    |(r:ℝ) * avg S (fun i => c i^d)| ≤ W * C^(d-2) := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
  have e : |avg S (fun i => c i^d)| ≤ avg S (fun i => c i^2 * C^(d-2)) :=
    (abs_average _ _).trans (avg_mono fun i hi => point_power (hc i hi) hd)
  rw [avg_mul_right] at e
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (r:ℝ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

def first (C W : ℝ) (j : ℕ) := if j = 1 then 0 else W*C^(j-2)
def second (C W : ℝ) (j : ℕ) := W*C^(2*j-2)

structure Population (S : Row n) (c : Fin n → ℝ) (r : ℕ) (C W : ℝ) : Prop where
  nonempty : S.Nonempty
  radius : 0 ≤ C
  cap : ∀ i ∈ S, |c i| ≤ C
  center : avg S c = 0
  energy : (r:ℝ)*avg S (fun i => c i^2) ≤ W

theorem Population.one (h : Population S c r C W) (j : ℕ) :
    |(r:ℝ)*avg S (fun i => c i^(j+1))| ≤ first C W (j+1) := by
  cases j with
  | zero => simp [first,h.center]
  | succ j =>
    simp only [first,Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte]
    exact population_power h.cap h.radius h.energy (by omega)

theorem Population.two (h : Population S c r C W) (j : ℕ) :
    |(r:ℝ)*avg S (fun i => (c i^2)^(j+1))| ≤ second C W (j+1) := by
  simp only [← pow_mul,second]
  exact population_power h.cap h.radius h.energy (by omega)

theorem Population.lin_even (h : Population S c r C W) (a : Recurrence (first C W) A 8)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (lin c X)^(2*d)) ≤ A (2*d) :=
  (centered_compare ht c d hd).trans
    ((le_abs_self _).trans (a.bound h.nonempty h.one hs (by omega)))

theorem Population.power_two (h : Population S c r C W) (a : Recurrence (second C W) A 4)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (power c 2 X)^d) ≤ A d :=
  (square_compare ht c d hd).trans
    ((le_abs_self _).trans (a.bound h.nonempty h.two hs hd))

#print axioms Recurrence.bound
#print axioms Population.lin_even
#print axioms Population.power_two
end Erdos1020.Slice.Traces.Draw
