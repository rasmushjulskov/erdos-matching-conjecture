import Erdos1020General.PeakGoal
import Erdos1020General.SectionSpectral

/-! The eigenvalue of one deletion followed by uniform extension on a free section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {P t i j : ℕ}

def time (P t : ℕ) : ℝ := (t:ℝ)*(P+1-(t:ℝ))/P
def level (P i : ℕ) : ℝ := (i:ℝ)*(P+1-(i:ℝ))/P

theorem time_pos (ht : 1 ≤ t) (h : t ≤ P) : 0 < time P t := by
  have hp : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have he : (0:ℝ) < t := by exact_mod_cast ht
  have hl : (t:ℝ) ≤ P := by exact_mod_cast h
  exact div_pos (mul_pos he (by linarith)) hp

theorem previous (ht : 1 ≤ t) (hj : j ≤ t) :
    EMC.Spec.ratio (t-1) t j = ((t:ℝ)-j)/t := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  induction j with
  | zero => simp [EMC.Spec.ratio, tp.ne']
  | succ j ih =>
    have l : j < t := by omega
    have q : (j:ℝ) < t := by exact_mod_cast l
    rw [ratio_step,ih (by omega),Nat.cast_sub (by omega : j ≤ t-1),
      Nat.cast_sub ht,Nat.cast_sub (by omega : j ≤ t),Nat.cast_one,Nat.cast_succ]
    have hq : (t:ℝ)-j ≠ 0 := by linarith
    field_simp
    ring

def returnRate (P t j : ℕ) : ℝ :=
  signed t t j * signed (t-1) t j * signed (P-t) (P-(t-1)) j * signed (P-t) (P-t) j

theorem return_eq (ht : 1 ≤ t) (h : 2*t ≤ P) (hj : j ≤ t) :
    time P t * (1-returnRate P t j) = level P j := by
  have hp : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have he : (0:ℝ) < t := by exact_mod_cast ht
  have hl : (t:ℝ) ≤ P := by exact_mod_cast (by omega : t ≤ P)
  have hz : (0:ℝ) < P+1-(t:ℝ) := by linarith
  have e : EMC.Spec.ratio (P-t) (P-(t-1)) j =
      ((P:ℝ)+1-t-j)/(P+1-(t:ℝ)) := by
    have v := previous (t := P-(t-1)) (by omega) (show j ≤ P-(t-1) by omega)
    rw [show P-(t-1)-1 = P-t by omega, Nat.cast_sub (by omega : t-1 ≤ P),
      Nat.cast_sub ht,Nat.cast_one,show (P:ℝ)-(t-1:ℝ) = P+1-t by ring] at v
    exact v
  have unit : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have s : returnRate P t j = ((t:ℝ)-j)/t * (((P:ℝ)+1-t-j)/(P+1-(t:ℝ))) := by
    unfold returnRate signed
    rw [ratio_self hj,ratio_self (by omega : j ≤ P-t),previous ht hj,e]
    linear_combination (((-1:ℝ)^j)^2 + 1) * (((t:ℝ)-j)/t) * (((P:ℝ)+1-t-j)/(P+1-(t:ℝ))) * unit
  rw [s,time,level]
  field_simp
  ring

#print axioms previous
#print axioms return_eq
end Erdos1020.Slice.Traces.Peak
