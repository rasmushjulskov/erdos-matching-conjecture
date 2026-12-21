import Erdos1020General.SectionSquare

/-! Recenter the higher disjoint multipliers at the midpoint of their
spectral interval. This keeps the mixed term in the upper bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def c₁ (n k r : ℕ) := lo r (n-r)*(1-xParam k)/2
def c₂ (n k r : ℕ) := lo r (n-r)*(1+xParam k)/2

def middle (k r : ℕ) (g : Row n → ℝ) (X : Row n) :=
  Drest r g X + c₁ n k r * rest r g X

theorem scalar_band {a x U V W : ℝ} (h : Band a (a*x) U V W) :
    W+2*(a*(1-x)/2)*V+(a*(1-x)/2)^2*U ≤ (a*(1+x)/2)^2*U := by
  linarith only [h.2.2]

theorem combination (r : ℕ) (f g : Row n → ℝ) (a : ℝ) :
    ip r (fun X => f X+a*g X) (fun X => f X+a*g X) =
    ip r f f + 2*a*ip r f g + a^2*ip r g g := by
  unfold ip dot
  rw [← avg_mul_left,← avg_add,← avg_mul_left,← avg_add]
  exact avg_congr fun X _ => by ring

theorem middle_norm (f : Frame k r M T) (hk : 3 ≤ k) (G : Family n) (H : Row n → ℝ) :
    let Q := middle k r (upperTest k r G H)
    ip r Q Q ≤ c₂ n k r ^ 2 * (lowWeight (k+1) r ^ 2 * higherLoss k r G H) := by
  have hr := f.hr
  have h : 2*r ≤ Fintype.card (Fin n) := by simpa using f.room_all
  have e := scalar_band (projected_range hk hr f.ground (upperTest k r G H))
  dsimp only
  unfold middle
  rw [combination,second_pair (by omega) h,first_pair (by omega) h,
    rest_pair (by omega) (by omega),cost_scale f]
  exact e

theorem middle_zero (f : Frame k r M T) (g : Row n → ℝ) :
    mean r (middle k r g) = 0 := by
  have hr := f.hr
  have h : 2*r ≤ Fintype.card (Fin n) := by simpa using f.room_all
  have a : mean r (Drest r g) = 0 := (van_Drest (by omega) h g).mean (by decide)
  have b : mean r (rest r g) = 0 := (van_rest (by omega) (by omega) g).mean (by decide)
  unfold mean middle
  unfold mean at a b
  rw [avg_add,avg_mul_left,a,b,mul_zero,zero_add]

theorem middle_young (f : Frame k r M T) (hk : 3 ≤ k) (G : Family n) (H : Row n → ℝ)
    (t : ℝ) :
    let V := gapField r G H
    let Q := middle k r (upperTest k r G H)
    2*t * ip r V Q ≤ t^2 * cov r V V + c₂ n k r ^ 2 *
      (lowWeight (k+1) r ^ 2 * higherLoss k r G H) := by
  let V := gapField r G H
  let Q := middle k r (upperTest k r G H)
  let C := shift V (mean r V)
  have m : ip r C Q = ip r V Q := by
    have e : avg (space r (Fin n)) Q = 0 := middle_zero f _
    unfold ip dot C shift
    simp only [sub_mul,avg_sub,avg_mul_left,e,mul_zero,sub_zero]
  have z : ip r C C = cov r V V := by
    rw [← centered_square f.within.le]
    simp only [ip,dot,C,shift,sq]
  have s : 2*t*ip r C Q ≤ t^2*ip r C C + ip r Q Q := by
    unfold ip dot
    rw [← avg_mul_left,← avg_mul_left,← avg_add]
    refine avg_mono fun X _ => ?_
    linarith only [sq_nonneg (C X*t-Q X)]
  rw [m,z] at s
  exact s.trans (add_le_add le_rfl (middle_norm f hk G H))

#print axioms scalar_band
#print axioms middle_norm
#print axioms middle_young
end Erdos1020.Slice.Ordered.Sections
