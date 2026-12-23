import Erdos1020General.OuterBars

/-! Omitting one uniform mark reduces the likelihood ratio with each
successive positive count, even when the last term disappears. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j s q : ℕ}

theorem first_chance (s m q : ℕ) : chance s m q 0 = avoid s m q := by
  simp [chance,avoid]

theorem chance_pos (hs : s ≤ q) (hi : i ≤ m) : 0 < chance s m q i := by
  unfold chance
  exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos hi)
    (by exact_mod_cast Nat.choose_pos (show s-i ≤ q by omega)))
    (by exact_mod_cast Nat.choose_pos (show s ≤ m+q by omega))

theorem step (hi : i ≤ m) (l : i < s) (h : s ≤ q) :
    chance s m q (i+1) =
      (((m:ℝ)-i)/((q:ℝ)-(s-i)+1))*(((s:ℝ)-i)/((i:ℝ)+1))*chance s m q i := by
  have a : (m.choose (i+1):ℝ)*((i:ℝ)+1) = m.choose i*((m:ℝ)-i) := by
    have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq m i)
    simpa [Nat.cast_sub hi] using e
  have b : (q.choose (s-i):ℝ)*((s:ℝ)-i) =
      q.choose (s-(i+1))*((q:ℝ)-(s-i)+1) := by
    have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq q (s-(i+1)))
    rw [show s-(i+1)+1 = s-i by omega,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (show s-(i+1) ≤ q by omega),Nat.cast_sub (show i+1 ≤ s by omega),
      Nat.cast_add,Nat.cast_one,Nat.cast_sub (show i ≤ s by omega)] at e
    linarith only [e]
  have lt : (0:ℝ) < q-(s-i)+1 := by
    linarith only [show (s:ℝ) ≤ q by exact_mod_cast h,Nat.cast_nonneg (α := ℝ) i]
  rw [chance,chance,← mul_div_assoc]
  congr 1
  field_simp
  linear_combination (q.choose (s-(i+1)):ℝ)*((q:ℝ)-(s-i)+1)*a -
    (m.choose i:ℝ)*((m:ℝ)-i)*b

theorem step_cost (p : Frame m r M T) (hs : s ≤ r) (i : ℕ) :
    (((m-1:ℕ):ℝ)-i)/(((T.card-r+1:ℕ):ℝ)-(s-i)+1) ≤
    ((m:ℝ)-i)/((T.card:ℝ)-(s-i)+1) := by
  have hm := p.hm
  have hr := p.hr
  have ht := p.room
  have s1 : (s:ℝ) ≤ r := by exact_mod_cast hs
  have z : (r:ℝ) ≤ ((T.card-r+1:ℕ):ℝ) := by exact_mod_cast (show r ≤ T.card-r+1 by omega)
  have z' : (r:ℝ) ≤ T.card := by exact_mod_cast (show r ≤ T.card by omega)
  have u : (0:ℝ) < ((T.card-r+1:ℕ):ℝ)-(s-i)+1 := by
    linarith only [z,s1,Nat.cast_nonneg (α := ℝ) i]
  have v : (0:ℝ) < T.card-(s-i)+1 := by linarith only [z',s1,Nat.cast_nonneg (α := ℝ) i]
  rw [div_le_div_iff₀ u v,p.after.1,p.pop,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  linarith only [s1,show 0 ≤ (i:ℝ)*r by positivity]

theorem adjacent (p : Frame m r M T) (hs : s ≤ r) (hi : i < m) (l : i < s) :
    chance s (m-1) (T.card-r+1) (i+1)*chance s m T.card i ≤
    chance s m T.card (i+1)*chance s (m-1) (T.card-r+1) i := by
  have ht := p.room
  have a : 0 ≤ ((s:ℝ)-i)/((i:ℝ)+1) := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast l.le)) (by positivity)
  rw [step (show i ≤ m-1 by omega) l (show s ≤ T.card-r+1 by omega),
      step hi.le l (show s ≤ T.card by omega),mul_right_comm _ (chance s m T.card i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (step_cost p hs i) a)
    (chance_nn _ _ _ _)) (chance_nn _ _ _ _)

theorem dropping (p : Frame m r M T) (hs : s ≤ r) (e : i ≤ j) (hj : j ≤ min s m) :
    chance s (m-1) (T.card-r+1) j*chance s m T.card i ≤
    chance s m T.card j*chance s (m-1) (T.card-r+1) i := by
  have ht := p.room
  induction j, e using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j h ih =>
    have u := adjacent p hs (show j < m by omega) (show j < s by omega)
    have v := ih (by omega)
    apply le_of_mul_le_mul_right _ (chance_pos (show s ≤ T.card by omega) (show j ≤ m by omega))
    linarith only [mul_le_mul_of_nonneg_right u (chance_nn s m T.card i),
      mul_le_mul_of_nonneg_left v (chance_nn s m T.card (j+1))]

#print axioms first_chance
#print axioms chance_pos
#print axioms step
#print axioms step_cost
#print axioms adjacent
#print axioms dropping
end Erdos1020.Slice.Traces.Outer
