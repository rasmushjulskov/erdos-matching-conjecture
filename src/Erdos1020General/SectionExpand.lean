import Erdos1020General.SectionBound

/-! Expand the primed covariance into its link payoff, mean correction,
cross term and diagonal term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ}

theorem dot_split (S : Row n) (t r : ℕ) (f g h w : Row n → ℝ) (s phi : ℝ) :
    dot (layer t S) f (K r S fun X => g X - s*h X + phi*w X) =
    dot (layer t S) f (K r S g) - s*dot (layer t S) f (K r S h) +
      phi*dot (layer t S) f (K r S w) := by
  unfold dot K
  simp only [avg_add,avg_sub,avg_mul_left,mul_add,mul_sub,mul_left_comm (f _)]

theorem pay_split (S : Row n) (t r : ℕ) (f g : Row n → ℝ) (A : ℝ) :
    dot (layer t S) f (fun Y => A-K r S g Y) =
      avg (layer t S) f*A - dot (layer t S) f (K r S g) := by
  unfold dot
  simp only [mul_sub,avg_sub,avg_mul_right]

def meanCost (A d g h : ℝ) := h+A*(1+d)*(g-h)-A
def cross (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  lastMean r a H * offMean r a H - c01 r a H

theorem primed_gap (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (s phi : ℝ) :
    let S := ground a
    let f := liftPart r a H
    covGap S (r-1) r f (primed k r a G H s phi) =
      dot (layer (r-1) S) f (paidField k r a G H) +
      lastMean r a H * meanCost (upWeight k r) (rate n r) (mean r (ind G)) (offMean r a H) -
      s * cross r a H + phi * covGap S (r-1) (r-1) f f := by
  have cap : r-1+r ≤ (ground a).card := by
    rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have h := dot_split (ground a) (r-1) r (liftPart r a H) (corrected k r a G H)
    (nested (r-1) H) (nested (r-1) (liftPart r a H)) s phi
  rw [shorten_right cap (Nat.sub_le _ _),shorten_right cap (Nat.sub_le _ _)] at h
  have d : dot (layer (r-1) (ground a)) (liftPart r a H) (K (r-1) (ground a) H) =
      c01 r a H := shorten_left (sub_room a room) (Nat.sub_le _ _) (part a H) H
  rw [d] at h
  have v := pay_split (ground a) (r-1) r (liftPart r a H) (corrected k r a G H) (upWeight k r)
  dsimp only
  unfold covGap
  rw [primed_mean a hr room,mean_lift a room]
  unfold primed paidField
  rw [h,v,mean_lift a room]
  unfold center meanCost cross
  ring

#print axioms primed_gap
#print axioms dot_split
end Erdos1020.Slice.Ordered.Sections
