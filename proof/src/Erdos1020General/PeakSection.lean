import Erdos1020General.PeakFree

/-! The slack on rows through a fixed label has an explicit constant, a free linear part and the disjoint residual. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {Y : Row n}

def shift (m r : ℕ) (G : Family n) (H : Row n → ℝ) (a : Fin n) :=
  label m r G H a / inflation n r

def minus (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  coord r (ground a) (scaled m r G H)

def plus (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  coord (r-1) (ground a) (part a (scaled m r G H))

theorem extra_room (p : Frame m r M T) : 2*r < n := by
  have := Nat.mul_le_mul_right r p.hm
  have := p.hr
  rw [p.ground,Nat.add_mul,one_mul]
  omega

theorem room (p : Frame m r M T) (a : Fin n) : r < (ground a).card := by
  have := extra_room p
  have hr := p.hr
  simp [ground]
  omega

theorem on_average (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground a)) (part a (scaled m r G H)) =
      mean r (scaled m r G H) + shift m r G H a := by
  have hr : 1 ≤ r := by have := p.hr; omega
  have h := inflation_pos hr p.within
  rw [shift,← coord_scaled p,coord,card_univ,Fintype.card_fin,
    mul_comm (inflation _ _),mul_div_cancel_right₀ _ h.ne']
  change _ = _ + (avg (layer (r-1) (ground a)) _ - mean r _)
  rw [add_sub_cancel]
  rfl

theorem off_average (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer r (ground a)) (scaled m r G H) =
      mean r (scaled m r G H) - rate n r * shift m r G H a := by
  rw [layer_split a (by have := p.hr; omega) (extra_room p).le,on_average p]
  ring

theorem disjoint_lin (p : Frame m r M T) (h : Y ∈ layer (r-1) (ground a))
    {u : Fin n → ℝ} (z : lin u (ground a) = 0) :
    K r (ground a) (lin u) Y = -rate n r * lin u Y := by
  have c : (ground a \ Y).card = n-r := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,
      ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have := p.hr
    omega
  have cap : r ≤ (ground a \ Y).card := by rw [c]; have := extra_room p; omega
  have b : lin u (ground a \ Y) = lin u (ground a) - lin u Y :=
    eq_sub_of_add_eq (sum_sdiff (mem_powersetCard.mp h).1)
  rw [K,restricted_lin u cap,c,b,z,rate]
  ring

theorem on_field (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (h : Y ∈ layer (r-1) (ground a)) :
    part a (slack m r G H) Y =
      avgSlack m r G H + shift m r G H a + lin (minus m r a G H) Y +
        residue r a (scaled m r G H) Y := by
  have hr := p.hr
  have hp := rate_pos (by omega) p.within
  have hb := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have c : (ground a \ Y).card = n-r := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,
      ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ne : (layer r (ground a \ Y)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [c]; have := extra_room p; omega)
  have e := disjoint_lin p h (coord_sum (by omega : 1 ≤ r) (room p a).le (scaled m r G H))
  rw [K] at e
  rw [residue,K]
  unfold offRest diff
  rw [avg_mul_left,avg_sub,avg_sub,avg_const ne,e,off_average p,part,slack,K_erase]
  unfold minus
  have d : avg (layer r (ground a \ Y)) (scaled m r G H) =
      (lowWeight (m+1) r)⁻¹ * K r (ground a) (upperTest m r G H) Y := by
    unfold scaled K
    rw [avg_mul_left]
  have l : mean r (scaled m r G H) =
      (lowWeight (m+1) r)⁻¹ * mean r (upperTest m r G H) := by
    unfold mean scaled
    rw [avg_mul_left]
  rw [d,l,avgSlack]
  unfold ground
  field_simp
  ring

#print axioms on_average
#print axioms off_average
#print axioms disjoint_lin
#print axioms on_field
end Erdos1020.Slice.Traces.Peak
