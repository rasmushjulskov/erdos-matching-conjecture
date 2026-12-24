import Erdos1020General.LinkPriceProject
import Erdos1020General.LinkPriceTransport

/-! The free-section insertion covariance, including its nonconstant
correction. The centred test is scaled by the new lower weight. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {X Y : Row n}

def linearOff (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  lin (minus m r a G H)

def demean (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  scaled m r G H X - avg (layer r (ground a)) (scaled m r G H)

def crossTerm (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  demean m r a G H X*linearOff m r a G H X-energyOff m r a G H

def projected (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  K r (ground a) (crossTerm m r a G H)

def response (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  condCov (ground a) Y (linearOff m r a G H) (U m r a G H)

theorem minus_zero (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    lin (minus m r a G H) (ground a) = 0 :=
  coord_sum (by have := p.hr; omega) (Peak.room p a).le _

theorem demean_K (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (room : r ≤ (ground a \ X).card) :
    K r (ground a) (demean m r a G H) X =
      rate n r * Peak.center m r a G H - rate n r * U m r a G H X := by
  have hr := p.hr
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have rho := rate_pos (by omega) p.within
  have av : mean r (scaled m r G H) =
      (lowWeight (m+1) r)⁻¹*mean r (upperTest m r G H) := by
    unfold mean scaled; rw [avg_mul_left]
  rw [Peak.center,avgSlack,Peak.U,part,slack,K_erase]
  unfold K demean
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr room),off_average p,av]
  unfold scaled
  rw [avg_mul_left]
  field_simp
  ring

theorem free_coord (p : Frame m r M T) (hy : Y ∈ parents r a) (G : Family n) (H : Row n → ℝ) :
    (r:ℝ)*avg (ground a \ Y) (minus m r a G H) = -xParam m * linearOff m r a G H Y := by
  have hr := p.hr
  have hm := p.hm
  have s : lin (minus m r a G H) (ground a \ Y) = -linearOff m r a G H Y :=
    eq_neg_of_add_eq_zero_left
      ((sum_sdiff (mem_powersetCard.mp hy).1).trans (minus_zero p a G H))
  rw [avg,parent_size p hy,Nat.cast_mul]
  unfold lin at s
  rw [s,xParam]
  field_simp

theorem response_factor (p : Frame m r M T) :
    lam m r*gain m r*(((m:ℝ)-1)*r*rate n r) = duration m r := by
  have hm := p.hm
  have hr := p.hr
  have h := Low.gap_positive hm hr
  have w := one_pos.trans_le (width_ge m hr)
  have u := r_pos hr
  have e : (0:ℝ) < m-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [duration_eq m hr,lam,gain,rate_eq hm hr p.ground,xParam]
  rw [show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
  field_simp

theorem response_id (p : Frame m r M T) (hy : Y ∈ parents r a)
    (G : Family n) (H : Row n → ℝ) :
    duration m r * response m r a G H Y = lam m r * gain m r *
      (energyOff m r a G H + projected m r a G H Y -
        xParam m*rate n r*linearOff m r a G H Y*(zed m r a G H Y-Peak.center m r a G H)) := by
  have hr := p.hr
  have hm := p.hm
  have b := Nat.mul_le_mul_right r hm
  have h := Peak.room p a
  have room : 1+r ≤ (ground a \ Y).card := by rw [parent_size p hy]; omega
  have g (i) (hi : i ∈ ground a \ Y) :
      avg (layer r ((ground a \ Y).erase i)) (demean m r a G H) =
        rate n r*Peak.center m r a G H - rate n r * U m r a G H (insert i Y) := by
    rw [← insert_K]
    apply demean_K p
    have e : ground a \ insert i Y = (ground a \ Y).erase i := by ext; simp; tauto
    rw [e,card_erase_of_mem hi]
    omega
  have q := point_cov room (minus m r a G H) _ (demean m r a G H) g
  have e : (((ground a \ Y).card-r:ℕ):ℝ) = ((m:ℝ)-1)*r := by
    rw [parent_size p hy,Nat.cast_sub (by omega : r ≤ m*r),Nat.cast_mul]; ring
  rw [e,free_coord p hy G H] at q
  rw [← response_factor p,mul_assoc _ (((m:ℝ)-1)*r*rate n r)]
  congr 1
  rw [response,linearOff,conditional_cov (by omega) (by omega) hy,q]
  have z := demean_K p a G H (X := Y) (by omega)
  unfold K at z
  unfold projected K crossTerm
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr (show r ≤ (ground a \ Y).card by omega)),z]
  unfold linearOff zed Peak.U
  ring

#print axioms demean_K
#print axioms response_factor
#print axioms response_id
end Erdos1020.Slice.LinkPrice
