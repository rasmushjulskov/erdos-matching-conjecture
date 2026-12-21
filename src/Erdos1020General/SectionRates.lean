import Erdos1020General.SectionSpectral

/-! Specialize the two-rank estimate to the population off one point.
The rank-three case has lower rank two and uses the same calculation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {S : Row n}

def gap (k r : ℕ) := 1-1/(k:ℝ)*(1/(r:ℝ))
def gap2 (k r : ℕ) := 1-2*(1/(k:ℝ))*(1/(r:ℝ))
def sigma2 (k r : ℕ) := (1/(k:ℝ))^2 * R r / (gap k r * gap2 k r)

theorem sizes (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    (r-1)+r ≤ (ground a).card ∧ (ground a).card-r = k*r-2 ∧
    (ground a).card-(r-1) = k*r-1 := by
  have large := Nat.mul_le_mul_right r hk
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,pop,Nat.succ_mul]
  omega

theorem lo_x {t q : ℕ} (hk : 2 ≤ k) (e : k*(t-1) ≤ q-1) :
    lo t q ≤ 1/(k:ℝ) := by
  by_cases hx : q-1 = 0
  · simp [lo,hx]
  have hx' : 0 < q-1 := by omega
  have dq : (0:ℝ) < (q-1:ℕ) := by exact_mod_cast hx'
  have dk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [lo,div_le_div_iff₀ dq dk,one_mul,mul_comm]
  exact_mod_cast e

theorem sigma_eq (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    Slice.factor (ground a).card (r-1) r 1 = sigma2 k r := by
  have h := sizes a hk hr pop
  have l : 2 < k*r := by nlinarith
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have lt : (2:ℝ) < k*(r:ℝ) := by exact_mod_cast l
  have p1 : 0 < (k:ℝ)*r-1 := by linarith
  have p2 : 0 < (k:ℝ)*r-2 := by linarith
  rw [Slice.factor,h.2.1,h.2.2,ratio_one,ratio_one,
    Nat.cast_sub (by omega : 2 ≤ k*r),Nat.cast_sub (by omega : 1 ≤ k*r),
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,sigma2,R,gap,gap2]
  rw [show 1-1/(k:ℝ)*(1/(r:ℝ)) = ((k:ℝ)*r-1)/(k*r:ℝ) by field_simp,
    show 1-2*(1/(k:ℝ))*(1/(r:ℝ)) = ((k:ℝ)*r-2)/(k*r:ℝ) by field_simp]
  field_simp

theorem off_spectral (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) (hf : Van (ground a) (r-1) 1 f) :
    let S := ground a
    let x := 1/(k:ℝ)
    dot (layer r S) (K (r-1) S f) (K (r-1) S f) ≤ sigma2 k r *
      (x * dot (layer (r-1) S) f f + (1-x) * dot (layer (r-1) S) (op (r-1) S f) f) := by
  obtain ⟨room,e,d⟩ := sizes a hk hr pop
  have m1 : k*(r-1) = k*r-k := by rw [Nat.mul_sub,Nat.mul_one]
  have m2 : k*(r-1-1) = k*r-k-k := by rw [Nat.mul_sub,Nat.mul_one,m1]
  have hx : 1/(k:ℝ) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
  dsimp only
  rw [← sigma_eq a hk hr pop]
  exact two_sizes (by omega) (by omega) room hx
    (lo_x hk (by omega)) (lo_x hk (by omega)) (lo_x hk (by omega)) f hf

#print axioms sigma_eq
#print axioms off_spectral
end Erdos1020.Slice.Ordered.Sections
