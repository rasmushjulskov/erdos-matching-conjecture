import Erdos1020General.LayerNorm

/-! Disjoint averaging multiplied by m. On degree two and higher
the norm bound is 1/2 for two or three roles and 1/4 for more. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {a b : ℝ} {f g : Row n → ℝ}

def reserve (m : ℕ) := allowance m-damp m

theorem reserve_pos (m : ℕ) : 0 < reserve m := by
  unfold reserve allowance damp
  split_ifs <;> norm_num

theorem allowance_lo (m : ℕ) : damp m^2 ≤ allowance m^2 := by
  unfold allowance damp
  split_ifs <;> norm_num

theorem Size.cap (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) :
    blend b (quad m n (t+1)) (quad m n t) * blend b (quad m n t) (quad m n (t-1)) ≤
      (m:ℝ)^2 * reserve m^2 := by
  rw [s.q_top,s.q_mid,s.q_bot]
  by_cases e2 : m = 2
  · have h : zVal m t = yVal t / 2 := by rw [e2,zVal,yVal,div_div]; push_cast; ring
    have low : 0 ≤ yVal t := by unfold yVal; positivity
    have high : yVal t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) s.data.2.1
    rw [two e2,h]
    exact (product_two low high).trans_eq (by norm_num [e2,reserve,allowance,damp])
  have hm : 3 ≤ m := by have := s.hm; omega
  obtain ⟨y0,y1,z0,z1⟩ := s.y_range hm
  by_cases e : m=3
  · exact (product_three y0 y1 z0 z1 hb bb).trans_eq (by norm_num [e,reserve,allowance,damp])
  have g : 4 ≤ m := by have := s.hm; omega
  refine (product_four y0 y1 z0 (s.z_four g) hb bb).trans ?_
  rw [reserve,allowance_eq hm,damp_eq hm,ite_eq_right e]
  nlinarith only [show (4:ℝ) ≤ m by exact_mod_cast g]

theorem Size.cap_scaled (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) :
    blend b (quad m n (t+1)) (quad m n t) * multiplier n t b ≤ reserve m^2 := by
  have h := s.cap hb bb two
  have x : 0 < m := by have := s.hm; omega
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
  have e : blend b (quad m n t) (quad m n (t-1)) = (m:ℝ)^2 * multiplier n t b := by
    unfold multiplier blend quad mode
    ring
  rw [e] at h
  linarith only [h]

theorem Size.away_norm (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2)
    (u : Van univ t 2 f) (v : Van univ (t-1) 2 g) :
    blend b (norm (t+1) (away m t b f g)) (norm t (away m t b f g)) ≤
      reserve m^2*size2 t b f g := by
  have room := s.room
  have b0 : 0 ≤ b := by linarith
  refine (blend_mono b0 bb
    (away_one b0 bb u v (by omega : t+(t+1) ≤ n) m)
    (away_one b0 bb u v (by omega : t+t ≤ n) m)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (s.cap_scaled hb bb two) (size_nn b0 bb t f g))
  unfold blend
  ring

theorem nested_contract (r : ℕ) (h : j ≤ r) (hn : r ≤ n) (f : Row n → ℝ) :
    norm r (nested j f) ≤ norm j f := by
  have v : Van univ j 0 f := fun _ _ e => False.elim (Nat.not_lt_zero _ e)
  simpa [norm,ip,space,ratio] using nested_bound h (show r ≤ (univ : Row n).card by simpa) 0 f v

def op (m t j : ℕ) (b : ℝ) (f g h : Row n → ℝ) (X : Row n) :=
  away m t b f g X + damp m*nested j h X

theorem op_factor (m t j : ℕ) (hj : j+1 ≤ n) (b : ℝ) (f g h : Row n → ℝ) :
    reserve m * norm (j+1) (op m t j b f g h) ≤
      allowance m * (norm (j+1) (away m t b f g) + reserve m*damp m * norm j h) := by
  have p := reserve_pos m
  have d0 := damp_pos m
  have a : 0 ≤ allowance m := by unfold reserve at p; linarith
  have u := nested_contract (j+1) (Nat.le_succ j) hj h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ reserve m*damp m)) _) a)
  simp only [norm,ip,dot,← avg_mul_left,← avg_add]
  refine avg_mono fun X _ => ?_
  unfold op
  have e : allowance m = reserve m+damp m := by simp [reserve]
  rw [e]
  linarith only [mul_nonneg d0.le (sq_nonneg (away m t b f g X - reserve m*nested j h X))]

theorem Size.higher (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2)
    (u : Van univ t 2 f) (v : Van univ (t-1) 2 g) :
    blend b (norm (t+1) (op m t t b f g f)) (norm t (op m t (t-1) b f g g)) ≤
      allowance m^2*size2 t b f g := by
  have p := reserve_pos m
  have d0 := damp_pos m
  have a : 0 ≤ allowance m := by unfold reserve at p; linarith
  have room := s.room
  have ht := s.ht
  have b0 : 0 ≤ b := by linarith
  have h := op_factor m t t (by omega : t+1 ≤ n) b f g f
  have k := op_factor m t (t-1) (by omega : t-1+1 ≤ n) b f g g
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at k
  have z := blend_mono b0 bb h k
  have d := mul_le_mul_of_nonneg_left (s.away_norm hb bb two u v) a
  apply le_of_mul_le_mul_left _ p
  unfold size2 blend at z d ⊢
  unfold reserve at z d ⊢
  linarith only [z,d]

#print axioms Size.away_norm
#print axioms Size.higher
end Erdos1020.Slice.TwoLayer
