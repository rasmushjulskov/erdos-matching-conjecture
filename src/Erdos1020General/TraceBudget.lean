import Erdos1020General.TraceMoments

/-! The singleton price controls both moments by the same calculation. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t d : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {a c : ℝ}

theorem upper_price (hm : 2 ≤ m) (ht : 2 ≤ t) :
    price m (t+1) * lowerFail m (t+1) = (1-lowerFail m (t+1))*(1+1/(t:ℝ)) := by
  rw [← price_eq hm (by omega),fail_eq hm (by omega),Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem lower_price (hm : 2 ≤ m) (ht : 2 ≤ t) :
    retention m (t+1) * ((m:ℝ)+1/t) = m := by
  rw [retention,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp

theorem single_nn {f : Row n → ℝ} (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) :
    0 ≤ single s M f T := by
  rw [single_mean]
  exact (avg_range fun X _ => failed_range h M X).1

def Tier (m t d : ℕ) (c : ℝ) :=
  upWeight m t * (m * max (failure m t ^ d) (1/(m:ℝ))) ≤
    c * ((1-lowerFail (m+1) (t+1))*(1+1/(t:ℝ))) ∧
  lowWeight m t * (m * max (lowerFail m t ^ d) (1/(m:ℝ))) * ((m:ℝ)+1/t) ≤
    c * (m * lowerFail (m+1) (t+1))

theorem Frame.budget_bound (p : Frame m (t+1) M T) (o : OnLine (m+1) (t+1) G H)
    (hd : d=1 ∨ d=2) (c0 : 0 ≤ c) (h : Tier m t d c) :
    budget m t d M T G H ≤ c * mass m (t+1) G H T := by
  have hm := p.hm
  have hr := p.hr
  have b : 2 ≤ m := by omega
  have u : 2 ≤ t := by omega
  have z : 0 < (m:ℝ) := by positivity
  have g : m-1+t ≤ m*t-1 := by have := ChordCut.room b u rfl; omega
  have a (v : ℝ) : 1 ≤ (m:ℝ) * max v (1/(m:ℝ)) := by
    exact (by rw [mul_one_div,div_self z.ne'] : 1 ≤ (m:ℝ)*(1/(m:ℝ))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) z.le)
  have f := refusal_moment (s := t+1) (G := G) (f := ind G) b t p.size g hd
    (le_max_left (failure m t ^ d) (1/(m:ℝ))) (a _) (fun _ => le_rfl) T
  have l := refusal_moment (s := t) b t p.size (by omega) hd
    (by rw [endpoint_lower b u]; exact le_max_left (lowerFail m t ^ d) (1/(m:ℝ)))
    (a (lowerFail m t ^ d)) o.dom T
  obtain ⟨x,y⟩ := h
  rw [← upper_price (by omega) u] at x
  have d1 : lowWeight m t * (m * max (lowerFail m t ^ d) (1/(m:ℝ))) ≤
      c * (retention m (t+1) * lowerFail (m+1) (t+1)) := by
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1/t by positivity)
    refine y.trans_eq ?_
    have e := lower_price b u
    linarith only [congrArg (· * (c * lowerFail (m+1) (t+1))) e]
  have pay := mul_le_mul_of_nonneg_left (p.singletons o) c0
  rw [Nat.add_sub_cancel,mul_add] at pay
  refine le_trans ?_ pay
  rw [budget,Score]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left f (up_nonneg b u)).trans ?_
    rw [← mul_assoc,← mul_assoc c]
    exact mul_le_mul_of_nonneg_right x (single_nn (ind_range G) _ _ _)
  refine (mul_le_mul_of_nonneg_left l (low_pos b u).le).trans ?_
  rw [← mul_assoc,← mul_assoc c]
  exact mul_le_mul_of_nonneg_right d1 (single_nn o.range _ _ _)

theorem Frame.to_density (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (a1 : 1 ≤ a) (cost : 1-lowerFail (m+1) (t+1) ≤ a*upWeight m t) :
    mass m (t+1) G H T ≤ a*density m t T G H := by
  have ht := p.room
  have v := p.lower_mean o
  rw [Nat.add_sub_cancel] at v
  have l := mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr v)
  have z := mul_le_mul_of_nonneg_right a1
    (avg_range (S := layer t T) fun X _ => o.range X).1
  rw [gain_mean (by omega),Nat.add_sub_cancel,density,Score,upWeight]
  rw [upWeight] at l
  linarith only [l,z]

#print axioms Frame.budget_bound
#print axioms Frame.to_density
end Erdos1020.Slice.Traces
