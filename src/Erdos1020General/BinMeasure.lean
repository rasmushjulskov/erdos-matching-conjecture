import Erdos1020General.BinRaw

/-! Conditional expectations in the two small bins and the unnormalized
remainder. The lower bin is selected before the unused point is drawn. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r d : ℕ} {M T : Row n}

inductive Zone where
  | whole
  | fixed (d : ℕ)
  | other

def zoneWeight (s : ℕ) (M T : Row n) (z : Zone) (X : Row n) :=
  match z with
  | .whole => 1
  | .fixed j => (chance s M.card T.card j)⁻¹ * mask M j X
  | .other => 1-mask M 0 X-mask M 1 X

theorem zone_nn (s : ℕ) (M T : Row n) (z : Zone) (X : Row n) :
    0 ≤ zoneWeight s M T z X := by
  cases z with
  | whole => exact zero_le_one
  | fixed d =>
    exact mul_nonneg (inv_nonneg.mpr (chance_nn _ _ _ _)) (by unfold mask; split <;> norm_num)
  | other =>
    simp only [zoneWeight,mask]
    split_ifs <;> first | norm_num1; done | omega

theorem zone_fixed (hd : Disjoint M T) (hu : M ∪ T = univ)
    (sz : d ≤ min s M.card) (ht : s ≤ T.card) (f : Row n → ℝ) :
    mean s (fun X => zoneWeight s M T (.fixed d) X*f X) = block s d M f T := by
  simp only [mean,space,← hu,zoneWeight,mul_assoc,avg_mul_left,mask_split hd sz,
    inv_mul_cancel_left₀ (chance_pos sz ht).ne']

theorem zone_other (hd : Disjoint M T) (hu : M ∪ T = univ)
    (sz : 1 ≤ min s M.card) (f : Row n → ℝ) :
    mean s (fun X => zoneWeight s M T .other X*f X) =
      mean s f - chance s M.card T.card 0*block s 0 M f T -
        chance s M.card T.card 1*block s 1 M f T := by
  simp only [mean,space,← hu,zoneWeight,sub_mul,one_mul,avg_sub,mask_split hd sz,
    mask_split hd (Nat.zero_le (min s M.card))]

def fromUpper (r : ℕ) (f : Row n → Row n → ℝ) (X : Row n) :=
  avg (layer (r-1) X) (f X)

def fromLower (f : Row n → Row n → ℝ) (Y : Row n) :=
  extend Y (fun X => f X Y)

theorem by_upper (r : ℕ) (w : Row n → ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => w X * f X Y) = mean r (fun X => w X * fromUpper r f X) := by
  simp only [JointAvg,mean,fromUpper,avg_mul_left]

theorem by_lower (hr : 1 ≤ r) (hn : r ≤ n) (w : Row n → ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => w Y * f X Y) = mean (r-1) (fun Y => w Y * fromLower f Y) := by
  rw [couples hr hn]
  simp only [mean,fromLower,extend,avg_mul_left]

theorem Frame.fixed_upper (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight r M T (.fixed d) X * f X Y) =
      block r d M (fromUpper r f) T := by
  have a := p.hm
  have b := p.hr
  have v := p.room
  rw [by_upper]
  exact zone_fixed p.order.disjoint p.all (by rw [p.size]; omega) (by omega) _

theorem Frame.fixed_lower (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight (r-1) M T (.fixed d) Y * f X Y) =
      block (r-1) d M (fromLower f) T := by
  have a := p.hm
  have b := p.hr
  have v := p.room
  rw [by_lower (by omega) p.within.le]
  exact zone_fixed p.order.disjoint p.all (by rw [p.size]; omega) (by omega) _

theorem Frame.other_upper (p : Frame m r M T) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight r M T .other X * f X Y) =
      JointAvg r f - failure (m+1) r * block r 0 M (fromUpper r f) T -
        lowerFail (m+1) r * block r 1 M (fromUpper r f) T := by
  have a := p.hm
  have b := p.hr
  rw [by_upper,zone_other p.order.disjoint p.all (by rw [p.size]; omega),chance_zero,
    p.old.1,p.singles.1]
  rfl

theorem Frame.other_lower (p : Frame m r M T) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight (r-1) M T .other Y * f X Y) =
      JointAvg r f - lowerFail (m+1) r * block (r-1) 0 M (fromLower f) T -
        feeLow m r * block (r-1) 1 M (fromLower f) T := by
  have a := p.hm
  have b := p.hr
  rw [by_lower (by omega) p.within.le,zone_other p.order.disjoint p.all (by rw [p.size]; omega),
    chance_zero,p.old.2,p.singles.2,couples (by omega : 1 ≤ r) p.within.le f]
  rfl

#print axioms zone_nn
#print axioms Frame.fixed_upper
#print axioms Frame.fixed_lower
#print axioms Frame.other_upper
#print axioms Frame.other_lower
end Erdos1020.Slice.Traces
