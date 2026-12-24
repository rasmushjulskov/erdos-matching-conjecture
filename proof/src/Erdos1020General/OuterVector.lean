import Erdos1020General.OuterOmission

/-! Add nonnegative charges by the squared Cauchy inequality. The
homogeneous form allows a different price on each class of counts. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {f g : Fin n → ℝ} {a b k l u v : ℝ}

theorem variance_nn (M : Row n) (f : Fin n → ℝ) :
    0 ≤ avg M (fun i => f i^2) := Draw.nonneg_average M fun _ _ => sq_nonneg _

theorem penalty_nn (M : Row n) (f : Fin n → ℝ) (a : ℝ) : 0 ≤ penaltyAt M f a :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (variance_nn M (fun i => f i-a)))

def joint (M : Row n) (f g : Fin n → ℝ) (a b : ℝ) :=
  a*b+(M.card:ℝ)^2*avg M (fun i => (f i-a)*(g i-b))

theorem joint_sq (M : Row n) (f g : Fin n → ℝ) (a b : ℝ) :
    joint M f g a b ^ 2 ≤ penaltyAt M f a * penaltyAt M g b := by
  let d i := f i-a
  let e i := g i-b
  have t : 0 ≤ avg M (fun i => (b*d i-a*e i)^2) := variance_nn M (fun i => b*d i-a*e i)
  have w : 0 ≤ b^2 * (avg M fun i => d i^2)+a^2 * (avg M fun i => e i^2)-
      2*a*b*(avg M fun i => d i*e i) := by
    refine le_trans t (le_of_eq ?_)
    rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_sub]
    exact avg_congr fun _ _ => by ring
  have z := cauchy M d e
  unfold joint penaltyAt
  dsimp only [d,e] at *
  linarith only [mul_nonneg (sq_nonneg (M.card:ℝ)) w,
    mul_le_mul_of_nonneg_left z (sq_nonneg ((M.card:ℝ)^2))]

theorem penalty_pair (M : Row n) (f g : Fin n → ℝ) (a b : ℝ) :
    penaltyAt M (fun i => f i+g i) (a+b) = penaltyAt M f a+penaltyAt M g b+2*joint M f g a b := by
  have e : (avg M fun i => ((f i+g i)-(a+b))^2) =
      (avg M fun i => (f i-a)^2)+(avg M fun i => (g i-b)^2)+
        2*(avg M fun i => (f i-a)*(g i-b)) := by
    rw [← avg_mul_left,← avg_add,← avg_add]
    exact avg_congr fun _ _ => by ring
  rw [penaltyAt,e,penaltyAt,penaltyAt,joint]
  ring

theorem penalty_add (kf : penaltyAt M f a ≤ k*u) (lg : penaltyAt M g b ≤ l*v)
    (k0 : 0 ≤ k) (l0 : 0 ≤ l) (u0 : 0 ≤ u) (v0 : 0 ≤ v) :
    penaltyAt M (fun i => f i+g i) (a+b) ≤ (k+l)*(u+v) := by
  have t := (joint_sq M f g a b).trans (mul_le_mul kf lg (penalty_nn M g b) (mul_nonneg k0 u0))
  have h : (2*joint M f g a b)^2 ≤ (k*v+l*u)^2 := by
    linarith only [t,sq_nonneg (k*v-l*u)]
  have w : 2*joint M f g a b ≤ k*v+l*u := by
    have := add_nonneg (mul_nonneg k0 v0) (mul_nonneg l0 u0)
    nlinarith only [h,this]
  rw [penalty_pair]
  linarith only [kf,lg,w]

theorem penalty_scale (kf : penaltyAt M f a ≤ k*u) (c : ℝ) :
    penaltyAt M (fun i => c*f i) (c*a) ≤ (c*k)*(c*u) := by
  have e : (avg M fun i => (c*f i-c*a)^2) = c^2*(avg M fun i => (f i-a)^2) := by
    rw [← avg_mul_left]
    exact avg_congr fun _ _ => by ring
  rw [penaltyAt,e]
  rw [penaltyAt] at kf
  linarith only [mul_le_mul_of_nonneg_left kf (sq_nonneg c)]

theorem penalty_scale_zero (M : Row n) (f : Fin n → ℝ) (a : ℝ) :
    penaltyAt M (fun i => 0*f i) (0*a) = 0 := by
  simp [penaltyAt,avg]

theorem penalty_sum {α : Type*} (D : Finset α) (F : α → Fin n → ℝ) (A C B : α → ℝ)
    (lim : ∀ j ∈ D, penaltyAt M (F j) (A j) ≤ C j*B j)
    (c0 : ∀ j ∈ D, 0 ≤ C j) (b0 : ∀ j ∈ D, 0 ≤ B j) :
    penaltyAt M (fun i => ∑ j ∈ D, F j i) (∑ j ∈ D, A j) ≤
      (∑ j ∈ D, C j)*(∑ j ∈ D, B j) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [penaltyAt,avg]
  | @insert j D hj ih =>
    have j0 : j ∈ insert j D := mem_insert_self _ _
    have c := fun x (h : x ∈ D) => c0 x (mem_insert_of_mem h)
    have b := fun x (h : x ∈ D) => b0 x (mem_insert_of_mem h)
    have t := ih (fun x h => lim x (mem_insert_of_mem h)) c b
    simp only [sum_insert hj]
    exact penalty_add (lim j j0) t (c0 j j0) (sum_nonneg c) (b0 j j0) (sum_nonneg b)

#print axioms joint_sq
#print axioms penalty_pair
#print axioms penalty_add
#print axioms penalty_scale
#print axioms penalty_sum
end Erdos1020.Slice.Traces.Outer
