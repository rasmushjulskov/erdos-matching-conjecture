import Erdos1020General.SectionMain

/-! Retain the through-label expectation in the lower mixed moment, before
the correlation estimate for the off section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}

/-- The slack on a lower row is the average over its upper extensions. -/
def LF (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  dot (layer (r-1-1) (ground a)) (part a H) (part a (slack m r G H))

theorem lf_den (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (a : Fin n)
    (G : Family n) (H : Row n → ℝ) :
    den n m r * LF m r a G H =
      dot (layer (r-1-1) (ground a)) (part a H) (part a (value m r G H)) := by
  unfold LF dot part
  rw [← avg_mul_left]
  exact avg_congr fun X _ => by rw [mul_left_comm,value_eq hm hr pop]

theorem lf_lift (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (a : Fin n)
    (G : Family n) (H : Row n → ℝ) :
    LF m r a G H =
      dot (layer (r-1) (ground a)) (liftPart r a H) (part a (slack m r G H)) := by
  apply (mul_left_cancel₀ (den_pos hm hr pop).ne')
  rw [lf_den hm hr pop,← short_value (off_size hm hr pop).2.2]
  unfold dot part
  rw [← avg_mul_left]
  exact avg_congr fun Y _ => by rw [mul_left_comm (den n m r),value_eq hm hr pop]

theorem retained (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (ha : Final a)
    (ls : LSStatement m r) (p : Pair (m+1) r G H) :
    1/(m:ℝ) * (upWeight m r * offMean r a H -
      ((1-lowWeight m r*Sections.R r)*c00 r a H + lowWeight m r*Sections.R r*c01 r a H)) +
      kept m r * (den n m r * LF m r a G H) ≤
    Sections.factor m r * (den n m r * ip r (nested (r-1) H) (slack m r G H)) := by
  have h := off_pay hm hr pop ha ls p
  rw [Sections.mixed hm hr pop,split_avg a hm hr pop,lf_den hm hr pop]
  simp only [offMean,lastMean,dot,part,kept,Sections.factor] at h ⊢
  unfold part
  linarith only [h]

theorem eliminate_off {x B q W h g p a b t : ℝ} (pos : 0 < 1-x*q)
    (first : (1+x*q)*h = g + x*q*p)
    (second : (1+x*q)*W = (1-x*q)*a + 2*(x*q)*b)
    (ht : t = (1-B*q)/(1-x*q)) :
    (1-B)*g - ((1-B*q)*a + B*q*b) =
      (1+x*q)*((1-B)*h-t*W) - q*(x*(1-B)*p + (B-2*x*t)*b) := by
  rw [ht]
  have e := eliminate (B := B) pos first second
  dsimp only at e
  linarith only [e]

def charge (m r : ℕ) (h₀ : ℝ) :=
  Sections.R r * (1/(m:ℝ)*upWeight m r+(lowWeight m r-2*(1/(m:ℝ))*theta m r)*h₀)

theorem retained_balance (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1)
    (ha : Final a) (ls : LSStatement m r) (p : Pair (m+1) r G H)
    (guard : 2*(1/(m:ℝ))*theta m r ≤ lowWeight m r) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    1/(m:ℝ) * (Sections.factor m r * (upWeight m r*h-theta m r*ip r W (K r univ W)) -
      charge m r (offMean r a H)*lastMean r a H) +
      kept m r * (den n m r * LF m r a G H) ≤
    Sections.factor m r * (den n m r * ip r W (slack m r G H)) := by
  apply le_trans _ (retained hm hr pop ha ls p)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (x_pos hm).le
  have e := eliminate_off (B := lowWeight m r) (divisor hm r)
    (split_avg a hm hr pop H) (joint_lower a hm hr pop H) (t := theta m r) rfl
  have hz : 0 ≤ Sections.R r := by unfold Sections.R; positivity
  have u := mul_le_mul_of_nonneg_left (c01_le a hr (off_size hm hr pop).2.2 p)
    (mul_nonneg hz (sub_nonneg.mpr guard))
  dsimp only [charge,upWeight,Sections.factor]
  rw [e]
  linarith only [u]

#print axioms lf_lift
#print axioms retained_balance
end Erdos1020.Slice.LinkPrice
