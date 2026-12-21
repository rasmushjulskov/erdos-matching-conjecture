import Erdos1020General.LayerPair

/-! Action on a pair of centred linear functions, in the unnormalized
label coordinates. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {b : ℝ}

def spin (m t n j : ℕ) (b u v w : ℝ) :=
  (m:ℝ)*blend b (-(t:ℝ)/(n-(j+1):ℕ)*u) (-((t-1:ℕ):ℝ)/(n-(j+1):ℕ)*v) +
    damp m*((j:ℝ)/(j+1:ℕ)*w)

def co (m t j : ℕ) (b : ℝ) (u v w : Fin n → ℝ) (i : Fin n) :=
  spin m t n j b (u i) (v i) (w i)

theorem Size.spin_top (s : Size m t n) (b u v : ℝ) :
    spin m t n t b u v u =
      -step m t * (blend b u (trim t*v)-damp m*u/(1+shift m t)) := by
  obtain ⟨a,z,_,g,_⟩ := s.data
  have t1 : 1 ≤ t := by have := s.ht; omega
  have e : n-(t+1) = m*t-1 := by rw [s.pop,Nat.succ_mul]; omega
  have h : 1 ≤ m*t := by have := Nat.mul_le_mul_right t s.hm; omega
  rw [spin,e,Nat.cast_sub h,Nat.cast_mul,Nat.cast_one,Nat.cast_sub t1,Nat.cast_one,
    Nat.cast_add,Nat.cast_one,s.step_eq,step,trim,blend,blend]
  generalize (m:ℝ)*t-1 = p at g ⊢
  field_simp
  ring

theorem Size.spin_bottom (s : Size m t n) (b u v : ℝ) :
    spin m t n (t-1) b u v v =
      -(blend b u (trim t*v)-damp m*(trim t*v)) := by
  obtain ⟨a,z,_,_,_⟩ := s.data
  have t1 : 1 ≤ t := by have := s.ht; omega
  have e : n-t=m*t := by rw [s.pop,Nat.succ_mul]; omega
  rw [spin,Nat.sub_add_cancel t1,e,Nat.cast_mul,Nat.cast_sub t1,Nat.cast_one,
    trim,blend,blend]
  field_simp
  ring

theorem Size.spin_bound (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (u v : ℝ) :
    blend b (kap n (t+1:ℕ)*spin m t n t b u v u ^ 2)
      (kap n t*spin m t n (t-1) b u v v ^ 2) ≤
    allowance m ^ 2 * blend b (kap n t*u^2) (kap n (t-1:ℕ)*v^2) := by
  have p := kap_pos_nat (k := t) (n := n) (by have := s.ht; omega) (by have := s.room; omega)
  have f := mul_le_mul_of_nonneg_left (s.first_block hb bb two u (trim t*v)) p.le
  rw [s.spin_top,s.spin_bottom,mul_pow,neg_sq,neg_sq,← mul_assoc,s.scale_top,s.scale_bottom]
  unfold blend at f ⊢
  linarith only [f]

theorem Size.co_bound (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (u v : Fin n → ℝ) :
    blend b (variance (t+1) (co m t t b u v u)) (variance t (co m t (t-1) b u v v)) ≤
      allowance m ^ 2 * blend b (variance t u) (variance (t-1) v) := by
  have h := sum_le_sum (s := univ) fun i _ => s.spin_bound hb bb two (u i) (v i)
  simpa only [blend,variance,co,sum_add_distrib,← mul_sum] using h

theorem co_lin (m t j : ℕ) (b : ℝ) (u v w : Fin n → ℝ) (X : Row n) :
    lin (co m t j b u v w) X = spin m t n j b (lin u X) (lin v X) (lin w X) := by
  simp only [lin,co,spin,blend,sum_add_distrib,← mul_sum]

theorem co_zero {u v w : Fin n → ℝ} (zu : ∑ i, u i = 0)
    (zv : ∑ i, v i = 0) (zw : ∑ i, w i = 0) (m t j : ℕ) (b : ℝ) :
    ∑ i, co m t j b u v w i = 0 := by
  simpa [lin,zu,zv,zw,spin,blend] using co_lin m t j b u v w univ

#print axioms Size.co_bound
#print axioms co_zero
end Erdos1020.Slice.TwoLayer
