import Erdos1020General.NodeMean

/-! Sampling a function of the labels from a lower row, with the loss of the square of its mean retained. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n t : ℕ} {u c : Fin n → ℝ}

def centre (t : ℕ) (u : Fin n → ℝ) (Y : Row n) := lin u Y-(t:ℝ)/n*∑ i, u i

theorem centre_mean (ht : t ≤ n) (u : Fin n → ℝ) : mean t (centre t u) = 0 := by
  have e := linear_mean ht u
  have a := avg_const (powersetCard_nonempty.mpr (by simpa using ht) :
    (space t (Fin n)).Nonempty) ((t:ℝ)/n*∑ i, u i)
  unfold mean at e ⊢
  unfold centre
  rw [avg_sub,e,a,lin,sub_self]

theorem centre_square (h1 : 1 ≤ t) (ht : t < n) (u : Fin n → ℝ) :
    ip t (centre t u) (centre t u) = kap n t*(∑ i, u i^2-(∑ i, u i)^2/n) := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let a := (∑ i, u i)/(n:ℝ)
  let w := fun i => u i-a
  have z : ∑ i, w i = 0 := by
    simp only [w,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ n0,sub_self]
  have s : ∑ i, w i^2 = ∑ i, u i^2-(∑ i, u i)^2/n := by
    simp only [w,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum,← sum_mul]
    unfold a
    field_simp
    ring
  rw [← s]
  change _ = variance t w
  rw [variance_eq h1 ht z]
  unfold ip dot mean
  apply avg_congr
  intro Y hy
  have e : centre t u Y = lin w Y := by
    simp only [centre,lin,w,sum_sub_distrib,sum_const,(mem_powersetCard.mp hy).2,nsmul_eq_mul]
    unfold a
    ring
  rw [e]
  ring

theorem kap0 (ht : t ≤ n) : 0 ≤ kap n t := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [kap]
  have a : (t:ℝ) ≤ n := by exact_mod_cast ht
  have b : (1:ℝ) ≤ n := by exact_mod_cast h
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr a))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr b))

theorem square_spread (h1 : 1 ≤ t) (ht : t < n) {b : ℝ} (h : ∀ i, |c i| ≤ b) :
    ip t (centre t fun i => c i^2) (centre t fun i => c i^2) ≤
      (b^2-(∑ i, c i^2)/n)*variance t c := by
  rw [centre_square h1 ht,variance]
  have e : ∑ i, (c i^2)^2 ≤ b^2*∑ i, c i^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [sq (c i^2)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2) (sq_nonneg _)
  have k := mul_le_mul_of_nonneg_left e (kap0 ht.le)
  linear_combination k

theorem weighted_spread (h1 : 1 ≤ t) (ht : t < n) {b : ℝ} {g : Fin n → ℝ}
    (h : ∀ i, |g i| ≤ b) :
    ip t (centre t fun i => c i*g i) (centre t fun i => c i*g i) ≤ b^2*variance t c := by
  rw [centre_square h1 ht,variance]
  have e : ∑ i, (c i*g i)^2 ≤ b^2*∑ i, c i^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2) (sq_nonneg _)
  have z : 0 ≤ (∑ i, c i*g i)^2/(n:ℝ) := by positivity
  have k := mul_le_mul_of_nonneg_left ((sub_le_self _ z).trans e) (kap0 ht.le)
  exact k.trans_eq (by ring)

/-! A bounded factor costs half its width against a centred function. -/
theorem pairing (ht : t ≤ n) {f g : Row n → ℝ} {l w s : ℝ} (z : mean t f = 0) (w0 : 0 < w)
    (s0 : 0 ≤ s) (e : ip t f f ≤ s^2)
    (h : ∀ Y ∈ space t (Fin n), l ≤ g Y ∧ g Y ≤ l+w) :
    |ip t f g| ≤ w*s/2 := by
  let P := fun Y => (g Y-l)/w
  have p : Probability t P := fun Y hy =>
    ⟨div_nonneg (sub_nonneg.mpr (h Y hy).1) w0.le,
      (div_le_one w0).mpr (by linarith only [(h Y hy).2])⟩
  have a : ip t f g = w*ip t f P := by
    have k : ip t f (fun _ => l) = 0 := by
      unfold ip dot
      rw [avg_mul_right,show avg (space t (Fin n)) f = 0 from z,zero_mul]
    rw [← add_zero (w*_),← k]
    unfold ip dot
    rw [← avg_mul_left,← avg_add]
    apply avg_congr
    intro Y _
    unfold P
    field_simp
    ring
  have q := p.quarter.trans_eq (by norm_num : (1:ℝ)/4 = (1/2)^2)
  have i := (Outer.ip_center ht f P z).trans ((mul_le_mul_of_nonneg_left q (nonneg _ _)).trans
    (mul_le_mul_of_nonneg_right e (sq_nonneg _)))
  rw [← mul_pow] at i
  have j := abs_le_of_sq_le_sq i (by positivity)
  rw [a,abs_mul,abs_of_pos w0]
  exact (mul_le_mul_of_nonneg_left j w0.le).trans_eq (by ring)

#print axioms centre_square
#print axioms square_spread
#print axioms weighted_spread
#print axioms pairing
end Erdos1020.Slice.Traces.Peak.Nodes
