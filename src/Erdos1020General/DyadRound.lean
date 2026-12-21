import Erdos1020General.DyadOps
import Erdos1020General.DyadPacked

/-! A dyadic product pays for both the discarded degrees and rounding in every retained coefficient. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

variable {g : Grid}

theorem ceiling_nat {a b : ℕ} (h : 0 < b) : a ≤ ceiling a b * b := by
  have p := Nat.mod_lt (a+b-1) h
  have u := Nat.mod_add_div (a+b-1) b
  rw [ceiling,Nat.mul_comm]
  omega

theorem ceiling_real {a b : ℕ} (h : 0 < b) :
    (a:ℝ) ≤ (ceiling a b:ℝ) * b := by exact_mod_cast ceiling_nat h

theorem unit_nat : 0 < unit := by unfold unit; positivity

theorem cast_abs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by simp

theorem keep_digit (t : Site g) (i : ℕ) (x y : ℤ) :
    |(x:ℝ) * t.mon i - (unit:ℝ) * ((y:ℝ) * t.mon i)| ≤
      ((x-(y <<< precision)).natAbs : ℝ) := by
  rw [← mul_assoc,← sub_mul,abs_mul,Int.shiftLeft_eq',← cast_abs]
  push_cast
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (t.mon_unit i))
  simp [unit,mul_comm]

theorem cut_fits (g : Grid) (l : Digits) : Fits g g.order (cut g l).1 := by
  induction l with
  | nil => simp [Fits,cut]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    rw [cut]
    dsimp only
    split
    · rename_i h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · exact h
      exact ih q e
    exact ih

theorem cut_err (t : Site g) (l : Digits) :
    |eval t.mon l - (unit:ℝ) * eval t.mon (cut g l).1| ≤ (cut g l).2 := by
  induction l with
  | nil => simp [cut,eval]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    rw [eval,cut]
    dsimp only
    split
    · dsimp only
      rw [eval,Nat.cast_add,mul_add,add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (keep_digit t i x _) ih)
    · dsimp only
      rw [Nat.cast_add,add_sub_assoc]
      apply (abs_add_le _ _).trans (add_le_add _ ih)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (t.mon_unit i)).trans_eq (cast_abs x)

theorem product_estimate {p q v : ℝ} {e f A B k : ℕ}
    (h : |(unit:ℝ)*x - p| ≤ e) (l : |(unit:ℝ)*y - q| ≤ f)
    (u : |p| ≤ A) (w : |q| ≤ B)
    (c : |p*q - (unit:ℝ)*v| ≤ k) :
    |(unit:ℝ)*(x*y)-v| ≤ (ceiling (e*(B+f)+A*f+k) unit:ℝ) := by
  have t := Slice.Certificate.product_error h l u w
  have m := (abs_add_le _ _).trans (add_le_add t c)
  rw [sub_add_sub_cancel,show (unit:ℝ)*x*(unit*y)-unit*v =
    ((unit:ℝ)*(x*y)-v)*unit by ring,abs_mul,abs_of_pos unit_pos] at m
  apply le_of_mul_le_mul_right _ unit_pos
  apply le_trans _ (ceiling_real unit_nat)
  push_cast
  exact m

#print axioms ceiling_real
#print axioms keep_digit
#print axioms cut_fits
#print axioms cut_err
#print axioms product_estimate
end Erdos1020.Dyad
