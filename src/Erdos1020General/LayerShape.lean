import Erdos1020General.LayerFirst

/-! Scale factors between the three layers t+1, t and t-1. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ}

def shift (m t : ℕ) := ((m:ℝ)+1)/(m*t-1)
def lower (m t : ℕ) := ((m:ℝ)*t+1)/(m*(t-1))
def step (m t : ℕ) := (m:ℝ)*t/(m*t-1)
def trim (t : ℕ) := ((t:ℝ)-1)/t

theorem Size.room (s : Size m t n) : 2*(t+1) ≤ n := by
  have t0 := s.ht
  exact le_trans (show 2*(t+1) ≤ 3*t by omega) (by
    rw [s.pop]
    exact Nat.mul_le_mul_right _ (show 3 ≤ m+1 from Nat.succ_le_succ s.hm))

theorem Size.data (s : Size m t n) :
    (2:ℝ) ≤ m ∧ (2:ℝ) ≤ t ∧ 0 < (m:ℝ)*t-2 ∧ 0 < (m:ℝ)*t-1 ∧ 0 < (t:ℝ)-1 := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast s.hm
  have b : (2:ℝ) ≤ t := by exact_mod_cast s.ht
  have e := mul_le_mul a b (by positivity) (by positivity)
  exact ⟨a,b,by linarith,by linarith,by linarith⟩

theorem Size.population (s : Size m t n) : (n:ℝ) = ((m:ℝ)+1)*t := by
  exact_mod_cast s.pop

theorem Size.shift_range (s : Size m t n) (hm : 3 ≤ m) :
    0 ≤ shift m t ∧ shift m t ≤ (if m = 3 then 4/5 else 5/7) ∧
      1+shift m t ≤ lower m t := by
  obtain ⟨a,b,_,g,h⟩ := s.data
  have r := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) m)
  rw [shift,lower]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ g]
    split
    · next eq => rw [eq] at r ⊢; push_cast at r ⊢; linarith only [r]
    next ne =>
      have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by have := s.hm; omega)
      linarith only [r,this]
  rw [← mul_le_mul_iff_left₀ (show 0 < (m:ℝ)*(t-1) by positivity),
    div_mul_cancel₀ _ (by positivity)]
  field_simp
  nlinarith only [a]

theorem Size.step_eq (s : Size m t n) :
    1+shift m t = (m:ℝ)*(t+1)/(m*t-1) := by
  have g := s.data.2.2.2.1
  unfold shift
  field_simp
  ring

theorem Size.scale_top (s : Size m t n) :
    kap n (t+1:ℕ) * step m t ^ 2 = kap n t * (1+shift m t) := by
  obtain ⟨a,b,_,g,_⟩ := s.data
  have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := s.room; omega)
  have z : 0 < (n:ℝ)-1 := by linarith
  rw [s.step_eq,kap,kap,Nat.cast_add,Nat.cast_one,step]
  rw [show (n:ℝ)-(t+1)=(m:ℝ)*t-1 by rw [s.population]; ring,
    show (n:ℝ)-t=(m:ℝ)*t by rw [s.population]; ring]
  generalize (m:ℝ)*t-1 = u at g ⊢
  field_simp

theorem Size.scale_bottom (s : Size m t n) :
    kap n (t-1:ℕ) = kap n t * lower m t * trim t ^ 2 := by
  obtain ⟨a,b,_,g,v⟩ := s.data
  have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := s.room; omega)
  have z : 0 < (n:ℝ)-1 := by linarith
  rw [kap,kap,Nat.cast_sub (show 1 ≤ t by have := s.ht; omega),Nat.cast_one,lower,trim]
  field_simp
  rw [s.population]
  ring

#print axioms Size.shift_range
#print axioms Size.scale_top
#print axioms Size.scale_bottom
end Erdos1020.Slice.TwoLayer
