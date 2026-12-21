import Erdos1020General.LayerLabel

/-! Explicit degree-two multipliers in the three consecutive layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n j : ℕ}

def quad (m n j : ℕ) := (m:ℝ)^2*ratio j (n-j) 2

def capA (y z : ℝ) := (1+y)/((1-z)*(1-2*z))
def capB (y z : ℝ) := (1-y)/(1-z)
def capC (y z : ℝ) := (1-y)*(1-2*y)/(1+z)

def yVal (t : ℕ) := 1/(t:ℝ)
def zVal (m t : ℕ) := 1/((m:ℝ)*t)

theorem quad_nn (m n j : ℕ) : 0 ≤ quad m n j :=
  mul_nonneg (sq_nonneg _) (ratio_nonneg _ _ _)

theorem ratio_two (hp : 1 ≤ j) (hn : j < n) :
    ratio j (n-j) 2 = ((j:ℝ)-1)/(n-j-1)*((j:ℝ)/(n-j)) := by
  rw [ratio_step,ratio_one,Nat.cast_sub hp,Nat.cast_one,Nat.cast_sub (show 1 ≤ n-j by omega),
    Nat.cast_one,Nat.cast_sub hn.le]

theorem Size.y_range (s : Size m t n) (hm : 3 ≤ m) :
    0 ≤ yVal t ∧ yVal t ≤ 1/2 ∧ 0 ≤ zVal m t ∧ zVal m t ≤ yVal t / 3 := by
  obtain ⟨a,b,_,_,_⟩ := s.data
  refine ⟨by unfold yVal; positivity,one_div_le_one_div_of_le (by norm_num) b,
    by unfold zVal; positivity,?_⟩
  rw [yVal,zVal,div_div,mul_comm (t:ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))

theorem Size.z_four (s : Size m t n) (hm : 4 ≤ m) : zVal m t ≤ yVal t / 4 := by
  have b := s.data.2.1
  rw [yVal,zVal,div_div,mul_comm (t:ℝ)]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))

theorem Size.q_top (s : Size m t n) :
    quad m n (t+1) = capA (yVal t) (zVal m t) := by
  have q := s.room
  obtain ⟨a,b,c,d,_⟩ := s.data
  rw [quad,ratio_two (by omega) (by omega),Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    show (n:ℝ)-(t+1)=m*(t:ℝ)-1 by rw [s.population]; ring,
    show (m:ℝ)*t-1-1=(m:ℝ)*t-2 by ring,capA,yVal,zVal,
    show 1-1/((m:ℝ)*t)=((m:ℝ)*t-1)/(m*t) by field_simp,
    show 1-2*(1/((m:ℝ)*t))=((m:ℝ)*t-2)/(m*t) by field_simp]
  field_simp [c.ne',d.ne']

theorem Size.q_mid (s : Size m t n) :
    quad m n t = capB (yVal t) (zVal m t) := by
  have q := s.room
  obtain ⟨a,b,_,d,_⟩ := s.data
  have h := s.ht
  rw [quad,ratio_two (by omega) (by omega),
    show (n:ℝ)-t=m*(t:ℝ) by rw [s.population]; ring,
    capB,yVal,zVal,show 1-1/((m:ℝ)*t)=((m:ℝ)*t-1)/(m*t) by field_simp]
  field_simp [d.ne']

theorem Size.q_bot (s : Size m t n) :
    quad m n (t-1) = capC (yVal t) (zVal m t) := by
  have q := s.room
  obtain ⟨a,b,_,_,_⟩ := s.data
  have h := s.ht
  rw [quad,ratio_two (by omega) (by omega),Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,
    show (n:ℝ)-(t-1)=m*(t:ℝ)+1 by rw [s.population]; ring,
    add_sub_cancel_right,capC,yVal,zVal,
    show 1+1/((m:ℝ)*t)=((m:ℝ)*t+1)/(m*t) by field_simp]
  field_simp
  ring

#print axioms Size.q_top
#print axioms Size.q_mid
#print axioms Size.q_bot
end Erdos1020.Slice.TwoLayer
