import Erdos1020General.RankOff

/-! The missing lower degree at an inserted point reduces the largest possible extension slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem cap_algebra {x R₀ A B u v U V t : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (x0 : 0 ≤ x) (y : R₀ ≤ 1) (s : u ≤ x+(1-x)*U)
    (q : v ≤ x*R₀+(1-x*R₀)*V) (z : V ≤ t) :
    A*u+B*v ≤ (1-x)*(A*U+B*V)+x*(A+B*(1-(1-R₀)*(1-t))) := by
  linarith only [mul_le_mul_of_nonneg_left s a,mul_le_mul_of_nonneg_left q b,
    mul_le_mul_of_nonneg_left z (mul_nonneg (mul_nonneg b x0) (sub_nonneg.mpr y))]

variable {Y : Row n} {i : Fin n} (f : Frame m r M T)
include f

theorem upper_insert (p : Pair (m+1) r G H) (ls : LSStatement m r)
    (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < H Y) (out : i ∉ Y) :
    let J := K r univ (upperTest m r G H)
    J Y ≤ (1-xParam m)*J (insert i Y) +
      xParam m*(upWeight m r+lowWeight m r*(1-eMin m r)) := by
  have hr := f.hr
  have hm := f.hm
  have hy' : r ≤ Yᶜ.card := by have := off_room f hy; omega
  have hx : r ≤ (insert i Y)ᶜ.card := by
    have := off_room f hy
    rw [card_compl,card_insert_of_notMem out]
    rw [card_compl] at this
    omega
  have e := (p.off_upper hm (by omega) f.ground ls (p.insert pos out)).2
  rw [K_nested (X := insert i Y) (S := univ) hx] at e
  have b := off_pair f p hy out
  have t : remR r ≤ 1 := by rw [remR,R_eq hr]; exact sub_le_self _ (by positivity)
  have z := cap_algebra (up_nonneg hm (by omega : 2 ≤ r)) (low_pos hm (by omega : 2 ≤ r)).le
    (x_pos hm).le t b.1 b.2 e
  have eq : 1-remR r = 1/(r:ℝ) := by rw [remR,R_eq hr]; ring
  dsimp only
  rw [K_test hy',K_test hx]
  rw [eq] at z
  exact z

theorem insert_le (p : Pair (m+1) r G H) (ls : LSStatement m r)
    (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < H Y) (out : i ∉ Y) :
    (1-xParam m)*slack m r G H (insert i Y) ≤ Z m r G H Y+
      gap m r * (lowWeight m r/lowWeight (m+1) r)*(1-eMin m r) := by
  have hr := f.hr
  have hm := f.hm
  have a := rate_pos (by omega) f.within
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have z := upper_insert f p ls hy pos out
  dsimp only at z
  rw [z_value f G H hy] at z
  have t : rate n r*gap m r = xParam m := by
    rw [rate_eq hm hr f.ground,div_mul_cancel₀ _ (gap_positive hm hr).ne']
  apply (mul_le_mul_iff_right₀ (mul_pos a b)).mp
  rw [mul_left_comm _ (1-xParam m),slack,mul_div_cancel₀ _ (mul_pos a b).ne',mul_add]
  have c : rate n r * lowWeight (m+1) r *
      (gap m r * (lowWeight m r/lowWeight (m+1) r)*(1-eMin m r)) =
      xParam m*lowWeight m r*(1-eMin m r) := by rw [← t]; field_simp
  rw [c]
  linarith only [z]

theorem parent_positive (p : Pair (m+1) r G H) (ls : LSStatement m r)
    (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < H Y) : 0 ≤ w m r G H Y := by
  have hr := f.hr
  apply div_nonneg _ (incl_pos f.hm f.hr).le
  refine div_nonneg (sum_nonneg fun I hi => ?_) (Nat.cast_nonneg _)
  have h := Outer.on_extension (by omega) hy hi
  obtain ⟨i,no,eq⟩ := difference_one (by omega) h.1 h.2
  apply (p.localizes f.hm (by omega) f.ground ls _ _).1
  rw [eq]
  exact p.insert pos no

#print axioms upper_insert
#print axioms insert_le
#print axioms parent_positive
end Erdos1020.Slice.Traces.Low
