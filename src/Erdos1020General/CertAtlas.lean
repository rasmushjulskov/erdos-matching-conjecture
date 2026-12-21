import Erdos1020General.CertLow
import Erdos1020General.CertHigh
import Erdos1020General.CertMiddle
import Erdos1020General.CertFar
import Erdos1020General.CertSmall
import Erdos1020General.CertMedium
import Erdos1020General.CertLarge

/-! The seven literal covers in the private witness packet. Their
arithmetic sign assumptions are local to the individual pieces. -/

namespace Erdos1020.Domains

inductive Region where
  | low | high | middle | far | small | medium | large

def plan : Region → Plan
  | .low => lowPlan
  | .high => highPlan
  | .middle => middlePlan
  | .far => farPlan
  | .small => smallPlan
  | .medium => mediumPlan
  | .large => largePlan

theorem plan_valid (z : Region) : (plan z).valid = true := by
  cases z with
  | low => exact low_valid
  | high => exact high_valid
  | middle => exact middle_valid
  | far => exact far_valid
  | small => exact small_valid
  | medium => exact medium_valid
  | large => exact large_valid

theorem complete {P : Region → ℕ → ℕ → Prop}
    (inputs : ∀ zone, Claims (P zone) (plan zone))
    (zone : Region) (k r : ℕ) (hk : 4 ≤ k) (hr : 3 ≤ r) : P zone k r :=
  Plan.covers (plan_valid zone) (inputs zone) k r hk hr

theorem size : lowPlan.size + highPlan.size + middlePlan.size + farPlan.size +
    smallPlan.size + mediumPlan.size + largePlan.size = 6383 := by
  rw [low_size,high_size,middle_size,far_size,small_size,medium_size,large_size]

#print axioms plan_valid
#print axioms complete
#print axioms size
end Erdos1020.Domains
