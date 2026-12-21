import Erdos1020General.RuleWeights

/-! The two exterior gaps and the upper and lower bounds for spending on marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def piMin (m : ℕ) : ℝ := if m ≤ 3 then 1/25 else 1/(2*((m:ℝ)+1))
def awayMin (m r : ℕ) : ℝ := if m ≤ 3 then 1/30 else if 24 ≤ r then 1/20 else 1/25

theorem Admissible.floors (h : Admissible u z) :
    piMin m ≤ u.book.pi ∧ awayMin m r ≤ u.book.gain := by
  rw [h.read_pi,h.read_gain,h.exterior]
  rcases h.frame.hm.eq_or_lt with rfl | hm
  · have a := three_exterior h.frame.hr h.frame.ground h.loss
    exact ⟨a.1.le,a.2.le⟩
  obtain ⟨a,b⟩ := exterior_floors hm h.frame.hr h.frame.ground h.loss h.previous.smaller
  refine ⟨le_trans ?_ a.le,le_trans ?_ b.le⟩
  · unfold piMin piFloor
    split_ifs <;> first | omega | norm_num
  unfold awayMin wFloor
  split_ifs <;> first | omega | norm_num

namespace Book
variable (v : Book n m r)

def largest :=
  1/(r:ℝ)*(markScale n m r*v.q-markScale n m r*v.ceilingSharp) +
    paidUpper m r*v.cost0 + (1-1/(r:ℝ))*lowerDebit m r*v.cost1

def lossResidual :=
  markScale n m r*(v.ceilingSharp-v.q) -
    (paidUpper m r*(2*v.cost0-feeTop m r*v.t0) + lowerDebit m r*(2*v.cost1-feeLow m r*v.t1))

def lastResidual := v.ceilingSharp-v.sep - singleCharge m r v.p0 v.p1 / markScale n m r

end Book

theorem Admissible.budget (h : Admissible u z) :
    feeTop m r*u.book.t0 ≤ u.book.cost0 ∧ feeLow m r*u.book.t1 ≤ u.book.cost1 :=
  h.frame.fees h.line

theorem Admissible.lossResidual (h : Admissible u z) : 0 ≤ u.book.lossResidual := by
  rw [Book.lossResidual,h.ceilingSharp,h.read_q]
  exact sub_nonneg.mpr (h.frame.sum_loss h.line).1

theorem Admissible.largest (h : Admissible u z) : 0 ≤ u.book.largest := by
  have hr := h.frame.hr
  have a := (h.frame.sum_loss h.line).2
  rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] at a
  rw [Book.largest,h.ceilingSharp,h.read_q]
  change 0 ≤ 1/(r:ℝ)*(markScale n m r*markMean m r u.M u.G u.H -
      markScale n m r*pointCap m r u.G u.H) +
    paidUpper m r*lossTop m r u.T u.G u.H +
    (1-1/(r:ℝ))*lowerDebit m r*lossLow m r u.T u.G u.H
  have rp : 0 < (r:ℝ) := by positivity
  field_simp
  linarith only [a]

theorem Admissible.lastResidual (h : Admissible u z) : 0 ≤ u.book.lastResidual := by
  rw [Book.lastResidual,h.ceilingSharp,sub_nonneg,div_le_iff₀ h.scale_pos,mul_comm _ (markScale n m r)]
  exact h.frame.mark_charge h.line.toPair h.last.mem

#print axioms Admissible.floors
#print axioms Admissible.budget
#print axioms Admissible.lossResidual
#print axioms Admissible.largest
#print axioms Admissible.lastResidual
end Erdos1020.Slice.Traces.Moments
