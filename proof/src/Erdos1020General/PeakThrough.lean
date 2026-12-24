import Erdos1020General.PeakCharge

/-! The through-label mean controls its linear projection. The bound uses the actual shift of the label. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n}

def premium (m r : ℕ) := lowWeight m r / lowWeight (m+1) r - 1
def allowance (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  (1 + premium m r * excess r G H - shift m r G H a)/lowWeight (m+1) r

def quota (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  (1+lo r (n-r))^2*(Ordered.Sections.R r*(1+rate n r)*energy m r G H) +
    (lo r (n-r))^2*(inflation (ground a).card (r-1) * allowance m r a G H)

theorem scale_mean (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    mean r (scaled m r G H) =
      (lowWeight (m+1) r)⁻¹-(1+premium m r*excess r G H) := by
  have hr := p.hr
  have hb := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f : mean r (scaled m r G H) =
      (lowWeight (m+1) r)⁻¹ * mean r (upperTest m r G H) := by
    unfold mean scaled
    rw [avg_mul_left]
  rw [f,o.test_average p.within.le,premium,upWeight]
  field_simp
  ring

theorem plus_norm (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    dot (layer (r-1) (ground a)) (lin (plus m r a G H)) (lin (plus m r a G H)) ≤
      allowance m r a G H := by
  let S := ground a
  let D := layer (r-1) S
  let f := part a (scaled m r G H)
  let c := (lowWeight (m+1) r)⁻¹
  have hr := p.hr
  have h := room p a
  have hb := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have t : 1 ≤ r-1 := by omega
  have g : r-1 < S.card := by unfold S; omega
  have u : dot D f f ≤ c*avg D f := by
    rw [dot,← avg_mul_left]
    apply avg_mono
    intro Y hy
    have e : insert a Y ∈ space r (Fin n) := by
      have off : a ∉ Y := fun b => notMem_erase _ _ ((mem_powersetCard.mp hy).1 b)
      exact mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_insert_of_notMem off,(mem_powersetCard.mp hy).2]; omega⟩
    have b := o.toPair.blend_prob (by omega) m p.hm _ e
    have e0 : 0 ≤ c := inv_nonneg.mpr hb.le
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right e0 b.2) (mul_nonneg e0 b.1)
  have d := (EMC.Spec.nonneg ..).trans_eq (splitting t g f)
  have v : allowance m r a G H = c*(c-avg D f) := by
    unfold allowance c D S f
    rw [on_average p,scale_mean p o]
    ring
  rw [v]
  change dot (layer (r-1) S) (lin (coord (r-1) S f)) (lin (coord (r-1) S f)) ≤ _
  unfold D at u ⊢
  nlinarith only [u,d,sq_nonneg (c-avg (layer (r-1) S) f)]

theorem quota_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    charge (ground a) (r-1) (minus m r a G H) ≤ quota m r a G H := by
  have hr := p.hr
  have h := room p a
  exact (minus_charge p o.toPair a).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (plus_norm p o a)
      (inflation_pos (by omega : 1 ≤ r-1) (by omega : r-1 < (ground a).card)).le)
    (sq_nonneg _)))

#print axioms scale_mean
#print axioms plus_norm
#print axioms quota_bound
end Erdos1020.Slice.Traces.Peak
