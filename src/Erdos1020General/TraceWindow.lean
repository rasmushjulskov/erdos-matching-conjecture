import Erdos1020General.TraceEnclose

/-! Move the two price comparisons and the final signs from the
rational endpoints to every actual layer. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n m t h : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {v : Cell} {c : ℚ}

theorem multistep {b b' f f' : ℝ} (m h : ℕ) (b0 : 0 ≤ b) (bb : b ≤ b')
    (f0 : 0 ≤ f) (ff : f ≤ f') :
    b*(m*max (f^h) (1/(m:ℝ))) ≤ b'*(m*max (f'^h) (1/(m:ℝ))) := by
  apply mul_le_mul bb _ (by positivity) (b0.trans bb)
  exact mul_le_mul_of_nonneg_left (max_le_max (pow_le_pow_left₀ f0 ff h) le_rfl) (Nat.cast_nonneg _)

theorem Cell.Encloses.tier (s : v.Encloses m t) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (test : v.priced m h c) : 0 ≤ (c:ℝ) ∧ Tier m t h c := by
  obtain ⟨c0,g,l⟩ := test
  have a : 0 ≤ (c:ℝ) := by exact_mod_cast c0
  have x := (Rat.cast_le (K := ℝ)).mpr g
  have y := (Rat.cast_le (K := ℝ)).mpr l
  push_cast [Rat.cast_max] at x y
  have b := low_pos hm ht
  have f := lower_pos hm ht
  refine ⟨a,?_,?_⟩
  · have u := multistep m h (up_nonneg hm ht) (sub_le_sub_left s.bl 1)
      (failure_pos hm ht).le s.d
    refine u.trans (x.trans (mul_le_mul_of_nonneg_left ?_ a))
    exact mul_le_mul (sub_le_sub_left s.eh 1) (add_le_add_right s.yl 1)
      (add_nonneg zero_le_one s.yn) (sub_nonneg.mpr (lower_lt (by omega) (by omega)).le)
  have w := multistep m h b.le s.bh f.le s.f
  refine le_trans (mul_le_mul w (add_le_add_right s.yh (m:ℝ)) (by positivity)
    (le_trans (by positivity) w)) (y.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.el (Nat.cast_nonneg _)) a

theorem amp_cast (m : ℕ) (hm : 3 ≤ m) : (amp m:ℝ) = allowance m := by
  rw [allowance_eq hm]
  by_cases e : m=3 <;> simp [amp,e]

theorem Frame.small_window (p : Frame m (t+1) M T) (o : OnLine (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T) (hm : 3 ≤ m) (hi : m ≤ 14) :
    (piFloor m:ℝ) < density m t T G H ∧ (wFloor m t:ℝ) < mass m (t+1) G H T := by
  have hr := p.hr
  have ht : 2 ≤ t := by omega
  have s := table_encloses hm ht
  have a := signs_table hm hi (show 2 ≤ min t 8 by omega) (by omega)
  let v := cell m (min t 8)
  let q := max (v.factor*piFloor m) (wFloor m (min t 8))
  obtain ⟨a1,price,first,second,lo,gap,mon⟩ := a
  obtain ⟨c0,x⟩ := s.tier (by omega) ht first
  obtain ⟨j0,y⟩ := s.tier (by omega) ht second
  have a0 : 1 ≤ (v.factor:ℝ) := by exact_mod_cast a1
  have cost : 1-lowerFail (m+1) (t+1) ≤ (v.factor:ℝ)*upWeight m t := by
    have r := (Rat.cast_le (K := ℝ)).mpr price
    push_cast at r
    exact (sub_le_sub_left s.el 1).trans (r.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left s.bh 1)
      (zero_le_one.trans a0)))
  have pq : (v.factor:ℝ)*piFloor m ≤ (q:ℝ) := by exact_mod_cast (le_max_left _ _ : v.factor*piFloor m ≤ q)
  have lq : (wFloor m t:ℝ) ≤ (q:ℝ) := by
    have w : wFloor m t = wFloor m (min t 8) := by
      unfold wFloor
      simp only [show min t 8 < 4 ↔ t < 4 by omega]
    rw [w]
    exact_mod_cast (le_max_right _ _ : wFloor m (min t 8) ≤ q)
  refine p.small_sign o ls hit ?_ a0 cost c0 x j0 y s.bl pq lq
  rw [Signs,← amp_cast _ hm,drift,damp_eq hm]
  have l := (Rat.cast_lt (K := ℝ)).mpr lo
  have g := (Rat.cast_lt (K := ℝ)).mpr gap
  have k := (Rat.cast_le (K := ℝ)).mpr mon
  unfold q
  push_cast [Rat.cast_max] at l g k ⊢
  exact ⟨l,g,k⟩

#print axioms Cell.Encloses.tier
#print axioms Frame.small_window
end Erdos1020.Slice.Traces
