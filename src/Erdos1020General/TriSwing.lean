import Erdos1020General.TriPrices

/-! Apply the available covariance inequality twice. After the first
pass we use the improved factor (1-l) for the variance. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {l q p x y c j : ℝ}

theorem swing_cut (s : Swing 2 (1/2) p x y) (p0 : 0 < p) (c0 : 0 ≤ c)
    (first : x ≤ c*p) (second : y ≤ j*p) (lt : l < 1) (le : l ≤ p)
    (sign : Signs 1 (37/16) ((1-l)*(13/16)^2) c j q) : q < p := by
  by_contra! h
  have h0 : 0 ≤ (1-l)*(13/16)^2 := mul_nonneg (sub_nonneg.mpr lt.le) (sq_nonneg _)
  have e := positive_cost sign h0 (by norm_num) p0 c0 h first (le_refl _)
  have a : drift 2 = 37/16 := by norm_num [drift,damp]
  have z : ((2 : ℕ):ℝ)*(1/2) = 1 := by norm_num
  have b := s l lt le (by rw [a,z]; exact e.1)
  rw [a,z,show allowance 2 = 13/16 by rfl] at b
  exact e.2.not_ge (b.trans (mul_le_mul_of_nonneg_left (sub_le_sub second le_rfl) h0))

theorem swing_pair (s : Swing 2 (1/2) p x y) (p0 : 0 < p)
    (alt : x ≤ 14/9*p ∧ y ≤ 7/6*p ∨ x ≤ 11/8*p ∧ y ≤ 5/4*p) :
    1/25 < p := by
  rcases alt with ⟨a,b⟩|⟨a,b⟩
  · exact swing_cut s p0 (by norm_num) a b zero_lt_one p0.le (by norm_num [Signs])
  have u : 3/100 < p :=
    swing_cut s p0 (by norm_num) a b zero_lt_one p0.le (by norm_num [Signs])
  exact swing_cut s p0 (by norm_num) a b (by norm_num) u.le (by norm_num [Signs])

theorem Frame.pair_prices (f : Frame 2 (t+1) M T) (o : OnLine 3 (t+1) G H) :
    budget 2 t 1 M T G H ≤ price1 t * factor2 t * density 2 t T G H ∧
    budget 2 t 2 M T G H ≤ price2 t * factor2 t * density 2 t T G H := by
  have ht : 2 ≤ t := by have := f.hr; omega
  have a : 1 ≤ factor2 t := le_max_left _ _
  have cost : 1-lowerFail 3 (t+1) ≤ factor2 t * upWeight 2 t := by
    rw [upWeight,Weights.two_eq ht]
    linarith only [show 2*(1-lowerFail 3 (t+1)) ≤ factor2 t from le_max_right _ _]
  have w := f.to_density o.toPair a cost
  have j := (price2_pos ht).le
  have c := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (lower_pos le_rfl ht).le) j
  rw [mul_assoc,mul_assoc]
  exact ⟨(f.budget_bound o (.inl rfl) c (tiers ht).1).trans
    (mul_le_mul_of_nonneg_left w c),(f.budget_bound o (.inr rfl) j (tiers ht).2).trans
    (mul_le_mul_of_nonneg_left w j)⟩

theorem Frame.pair_gap (f : Frame 2 (t+1) M T) (o : OnLine 3 (t+1) G H)
    (hit : ∃ X ∈ G, X ⊆ T) :
    1/25 < density 2 t T G H ∧ 1/30 < mass 2 (t+1) G H T := by
  have ht : 2 ≤ t := by have := f.hr; omega
  have p := f.density_pos o.toPair hit
  have s := f.swing o.toPair (LS3Hall.ls_two _ (by omega)) hit
  rw [Weights.two_eq ht] at s
  obtain ⟨x,y⟩ := f.pair_prices o
  have low : 1/25 < density 2 t T G H := by
    refine swing_pair s p ?_
    rcases ht.eq_or_lt with rfl|u
    · exact .inl ⟨x.trans (mul_le_mul_of_nonneg_right prices_small.1 p.le),
        y.trans (mul_le_mul_of_nonneg_right prices_small.2 p.le)⟩
    exact .inr ⟨x.trans (mul_le_mul_of_nonneg_right (prices_large u).1 p.le),
      y.trans (mul_le_mul_of_nonneg_right (prices_large u).2 p.le)⟩
  refine ⟨low,?_⟩
  have a := f.room
  have e := (fee_endpoint ht).2.2
  have u := f.lower_mean o.toPair
  rw [Nat.add_sub_cancel] at u
  have v := (avg_range (S := layer t T) fun X _ => o.range X).1
  rw [density,Score,upWeight,Weights.two_eq ht] at low
  rw [gain_mean (by omega),Nat.add_sub_cancel]
  linarith only [low,v,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr u)]

#print axioms swing_pair
#print axioms Frame.pair_gap
end Erdos1020.Slice.Traces
