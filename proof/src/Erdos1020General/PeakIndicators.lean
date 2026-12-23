import Erdos1020General.PeakPairing

/-! Use one inequality twice, with the through indicator and with the conditional off indicator. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {f : Row n → ℝ}

theorem bill (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n)
    (hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ f X ∧ f X ≤ 1) :
    (1+lo r (n-r))*dot (layer (r-1) (ground a)) f (lin (free m r a G H))
      - center m r a G H*(1-avg (layer (r-1) (ground a)) f)
      ≤ need m r a G H + noise m r a G H := by
  let D := layer (r-1) (ground a)
  let W := U m r a G H
  have e : dot D f W ≤ avg D W + avg D (neg W) := by
    rw [dot,← avg_add]
    apply avg_mono
    intro X hx
    obtain ⟨l,u⟩ := hf X hx
    rcases le_total (W X) 0 with z|z
    · exact (mul_nonpos_of_nonneg_of_nonpos l z).trans (by
        unfold neg; linarith only [le_max_left (-W X) 0])
    exact (mul_le_of_le_one_left z u).trans (le_add_of_nonneg_right (le_max_right _ _))
  have g : dot D f W =
      center m r a G H*avg D f + (1+lo r (n-r))*dot D f (lin (free m r a G H)) +
        dot D f (remainder m r a G H) := by
    rw [comm,dot_congr (fun _ hy => field p G H hy),add,add,scale,
      comm _ (lin _),comm _ (remainder m r a G H)]
    rw [dot,avg_mul_left]
  have mean_eq : avg D W = center m r a G H := field_mean p a G H
  rw [mean_eq] at e
  change dot D f W ≤ center m r a G H + need m r a G H at e
  have l := pair_floor p o a hf
  unfold D at g e
  linarith only [g,e,l]

theorem through_bill (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    (1+lo r (n-r))*onCov m r a G H - center m r a G H*failure r a (ind G)
      ≤ need m r a G H + noise m r a G H :=
  bill p o a (f := part a (ind G)) (fun X _ => ind_range G (insert a X))

theorem off_bill (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    (1+lo r (n-r))*(Ordered.Sections.R r * offCov m r a G H)
      - center m r a G H*(1-edgeOff r a G) ≤ need m r a G H + noise m r a G H := by
  have h := bill p o a (parent_range p G a)
  rw [parent_corr p,parent_mean p] at h
  exact h

#print axioms bill
#print axioms through_bill
#print axioms off_bill
end Erdos1020.Slice.Traces.Peak
