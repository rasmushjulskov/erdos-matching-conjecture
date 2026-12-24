import Erdos1020General.OuterGate
import Erdos1020General.MarkMono
import Erdos1020General.MarkPaid

/-! The lower row sits in the complete lower shadow. Lifting its weight
costs a factor at most (r-1)/r in centred squared norm. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {α : Type*}

theorem cauchy (D : Finset α) (f g : α → ℝ) :
    (avg D fun i => f i*g i)^2 ≤ (avg D fun i => f i^2)*(avg D fun i => g i^2) := by
  unfold avg
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq D f g) (sq_nonneg _)

theorem shift_square {D : Finset α} (d : D.Nonempty) (f : α → ℝ) :
    (avg D fun i => (f i-avg D f)^2) = (avg D fun i => f i^2)-(avg D f)^2 := by
  simp only [sub_sq,avg_add,avg_sub,avg_mul_right,avg_mul_left,avg_const d]
  ring

theorem upper_var {D : Finset α} (d : D.Nonempty) {f : α → ℝ}
    (a : ∀ i ∈ D, 0 ≤ f i ∧ f i ≤ 1) :
    (avg D fun i => (f i-avg D f)^2) ≤ avg D f*(1-avg D f) := by
  have b : (avg D fun i => f i^2) ≤ avg D f :=
    avg_mono fun i h => sq_le (a i h).1 (a i h).2
  rw [shift_square d]
  linarith only [b]

theorem factor_le (hr : 1 ≤ r) (ht : r ≤ n) : liftFactor n r ≤ 1-1/(r:ℝ) := by
  have hk : (0:ℝ) < r := by positivity
  have h : (0:ℝ) < ((n-(r-1):ℕ):ℝ) := by exact_mod_cast (show 0 < n-(r-1) by omega)
  rw [liftFactor]
  refine le_trans (mul_le_of_le_one_right (by positivity) ?_) ?_
  · rw [div_le_one h]
    exact_mod_cast (show n-r ≤ n-(r-1) by omega)
  · rw [Nat.cast_sub hr,Nat.cast_one,sub_div,div_self hk.ne']

theorem lifted_cost (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let a := avg (layer (r-1) T) H
    (avg (layer r T) fun X => nested (r-1) H X ^ 2) ≤
      a^2+(1-1/(r:ℝ))*(a*(1-a)) := by
  intro a
  have hr := p.hr
  have ht := p.room
  have t : r ≤ T.card := by omega
  have t' : r-1 ≤ T.card := by omega
  have v := nested_variance (Nat.sub_le r 1) t H
  have l := upper_var (powersetCard_nonempty.mpr t') fun X _ => o.range X
  have e : avg (layer r T) (nested (r-1) H) = a := avg_inc_marginal t (Nat.sub_le r 1) _
  have g : 0 ≤ liftFactor T.card r := by unfold liftFactor; positivity
  have c := avg_range (S := layer (r-1) T) fun X _ => o.range X
  have b := v.trans ((mul_le_mul_of_nonneg_left l g).trans
    (mul_le_mul_of_nonneg_right (factor_le (by omega : 1 ≤ r) t)
      (mul_nonneg c.1 (sub_nonneg.mpr c.2))))
  have q := shift_square (powersetCard_nonempty.mpr t) (nested (r-1) H)
  rw [e] at q
  dsimp only [a] at *
  linarith only [q,b]

theorem shadow (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let u := avg (layer r T) (ind G)
    let v := avg (layer (r-1) T) H
    v*(1-u) ≤ (1-1/(r:ℝ))*u*(1-v) := by
  intro u v
  have hr := p.hr
  have ht := p.room
  have t : r ≤ T.card := by omega
  have a : (avg (layer r T) fun X => ind G X^2) = u := by
    refine avg_congr fun X _ => ?_
    unfold ind
    split <;> norm_num
  have b : (avg (layer r T) fun X => ind G X * nested (r-1) H X) = v := by
    refine Eq.trans ?_ (avg_inc_marginal t (Nat.sub_le r 1) H)
    refine avg_congr fun X hx => ?_
    change ind G X * nested (r-1) H X = nested (r-1) H X
    by_cases h : X ∈ G
    · simp [ind,h]
    have z := o.lift (by omega) (in_space hx)
    have w := le_antisymm (z.2.trans (show ind G X ≤ 0 by simp [ind,h])) z.1
    rw [w,mul_zero]
  have c := cauchy (layer r T) (ind G) (nested (r-1) H)
  rw [a,b] at c
  have vu : 0 ≤ u := (avg_range fun X _ => ind_range G X).1
  have vv : 0 ≤ v := (avg_range fun X _ => o.range X).1
  rcases vv.eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero,mul_one]
    exact mul_nonneg (by linarith only [denom hr]) vu
  apply le_of_mul_le_mul_left _ h
  have d := c.trans (mul_le_mul_of_nonneg_left (lifted_cost p o) vu)
  dsimp only [v] at *
  linarith only [d]

#print axioms cauchy
#print axioms shift_square
#print axioms upper_var
#print axioms factor_le
#print axioms lifted_cost
#print axioms shadow
end Erdos1020.Slice.Traces.Outer
