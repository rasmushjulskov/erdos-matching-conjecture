import Erdos1020General.MarkCubic

/-! The two centered energies and the interval bound on the marks.
The last three centered inequalities come from moving the endpoints
by the exterior mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {S M T : Row n} {c : Fin n → ℝ} {a z C d w : ℝ}

def spread (w : ℝ) (S : Row n) (c : Fin n → ℝ) :=
  powMass w S (moved c (avg S c)) 2

theorem spread_nn (hw : 0 ≤ w) (S : Row n) (c : Fin n → ℝ) :
    0 ≤ spread w S c := mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _)

theorem Frame.mark_two (p : Frame m r M T) (c : Fin n → ℝ) :
    spread (kap n r) M c = powMass (kap n r) M c 2-markScale n m r*(avg M c)^2 := by
  rw [spread,centered_two,p.size,markScale]

theorem Frame.other_two (p : Frame m r M T) (hc : ∑ i, c i = 0) :
    spread (kap n r) T c = powMass (kap n r) T c 2-markScale n m r*ratio m r*(avg M c)^2 := by
  have t := card_pos.mpr p.nonempty.2
  rw [spread,centered_two,p.mean_balance hc,p.ratio_eq,markScale]
  field_simp

theorem Frame.total_two (p : Frame m r M T) (hc : ∑ i, c i = 0) :
    spread (kap n r) M c+spread (kap n r) T c+
      markScale n m r*(1+ratio m r)*(avg M c)^2 = variance r c := by
  change _ = powMass (kap n r) univ c 2
  rw [pow_join p,p.mark_two,p.other_two hc]
  ring

theorem Frame.top_two (p : Frame m r M T) (lo : ∀ i ∈ M, a ≤ c i) (hi : ∀ i ∈ M, c i ≤ z) :
    powMass (kap n r) M c 2 / markScale n m r ≤ (z+a)*avg M c-z*a ∧
    spread (kap n r) M c / markScale n m r ≤ (z-avg M c)*(avg M c-a) := by
  have q (i) (h : i ∈ M) : c i^2 ≤ (z+a)*c i-z*a := by
    linarith only [mul_nonneg (sub_nonneg.mpr (lo _ h)) (sub_nonneg.mpr (hi _ h))]
  have e := sum_le_sum q
  rw [sum_sub_distrib,← mul_sum,K5M2.sum_eq_card_mul_avg M c,sum_const,nsmul_eq_mul,p.size] at e
  have hm := p.hm
  have s : 0 < markScale n m r := mul_pos p.kap_pos (by positivity)
  have h := mul_le_mul_of_nonneg_left e p.kap_pos.le
  rw [p.mark_two,div_le_iff₀ s,div_le_iff₀ s,markScale,powMass]
  constructor <;> linarith only [h]

theorem end_cubic (hw : 0 ≤ w) (hi : ∀ i ∈ S, c i ≤ z) :
    powMass w S c 3 ≤ z*powMass w S c 2 := by
  rw [powMass,powMass,mul_left_comm z w]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [mul_sum]
  refine sum_le_sum fun i h => ?_
  linarith only [mul_le_mul_of_nonneg_right (hi i h) (sq_nonneg (c i))]

theorem centered_ends (hw : 0 ≤ w) (lo : ∀ i ∈ S, a ≤ c i) (hi : ∀ i ∈ S, c i ≤ z)
    (b : ℝ) :
    let f := moved c b
    (a-b)*powMass w S f 2 ≤ powMass w S f 3 ∧
    powMass w S f 3 ≤ (z-b)*powMass w S f 2 ∧
    powMass w S f 4 ≤ (z+a-2*b)*powMass w S f 3-(z-b)*(a-b)*powMass w S f 2 := by
  let f := moved c b
  have l (i) (h : i ∈ S) : a-b ≤ f i := sub_le_sub (lo i h) le_rfl
  have u (i) (h : i ∈ S) : f i ≤ z-b := sub_le_sub (hi i h) le_rfl
  refine ⟨?_,end_cubic hw u,?_⟩
  · change (a-b)*powMass w S f 2 ≤ powMass w S f 3
    rw [powMass,powMass,mul_left_comm _ w]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_sum]
    refine sum_le_sum fun i h => ?_
    linarith only [mul_le_mul_of_nonneg_right (l i h) (sq_nonneg (f i))]
  change powMass w S f 4 ≤ (z+a-2*b)*powMass w S f 3-(z-b)*(a-b)*powMass w S f 2
  rw [powMass,powMass,powMass,mul_left_comm _ w,mul_left_comm ((z-b)*(a-b)) w,
    ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i h => ?_
  linarith only [mul_nonneg (sq_nonneg (f i))
    (mul_nonneg (sub_nonneg.mpr (l i h)) (sub_nonneg.mpr (u i h)))]

#print axioms Frame.top_two
#print axioms Frame.total_two
#print axioms centered_ends
end Erdos1020.Slice.Traces
