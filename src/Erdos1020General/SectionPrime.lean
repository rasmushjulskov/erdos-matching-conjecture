import Erdos1020General.SectionCenters

/-! The corrected blend with the diagonal cancellation test added. Its
second moment is bounded by the four-point law for any two test weights. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def primed (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (s phi : ℝ) (X : Row n) :=
  corrected k r a G H X - s*nested (r-1) H X + phi*nested (r-1) (liftPart r a H) X

def law (A d g h p s phi : ℝ) :=
  (A*(1+d))^2*(g-h)+(1-s)^2*(h-p)+(1-s+phi)^2*p

def center (A d g h p s phi : ℝ) := h+A*(1+d)*(g-h)-s*h+phi*p

theorem primed_mean (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (s phi : ℝ) :
    avg (layer r (ground a)) (primed k r a G H s phi) =
      center (upWeight k r) (rate n r) (mean r (ind G))
        (offMean r a H) (lastMean r a H) s phi := by
  unfold primed nested
  rw [avg_add,avg_sub,avg_mul_left,avg_mul_left,corrected_mean a hr room,
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),mean_lift a room]
  rfl

theorem primed_mix (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (s phi : ℝ) (X : Row n) :
    primed k r a G H s phi X =
      mix4 (upWeight k r) (upWeight k r*(1+rate n r)) (1-s) (1-s+phi)
        (ind G X) (nested (r-1) (part a (ind G)) X) (nested (r-1) H X)
          (nested (r-1) (liftPart r a H) X) := by
  unfold primed corrected upperTest blend mix4 upWeight nested delta
  rw [avg_sub]
  ring

theorem avg_mix (a : Fin n) (room : 2*r ≤ n)
    (G : Family n) (H : Row n → ℝ) (A B C D : ℝ) :
    (avg (layer r (ground a)) fun X =>
       mix4 A B C D (ind G X) (nested (r-1) (part a (ind G)) X) (nested (r-1) H X)
          (nested (r-1) (liftPart r a H) X)) =
      mix4 A B C D (edgeOff r a G) (edgeOn r a G) (offMean r a H) (lastMean r a H) := by
  unfold mix4 nested
  simp only [avg_add,avg_mul_left,avg_sub,avg_inc_marginal (off_room a room) (Nat.sub_le _ 1),
    mean_lift a room]
  rfl

theorem loss {g m A d h p s phi : ℝ} (le : m ≤ g) (hd : 0 ≤ d) :
    mix4 (A^2) ((A*(1+d))^2) ((1-s)^2) ((1-s+phi)^2)
      (g+d*(g-m)) m h p ≤ law A d g h p s phi := by
  unfold mix4 law
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg A)
    (mul_nonneg hd (add_nonneg zero_le_one hd))) (sub_nonneg.mpr le)]

theorem primed_square (hr : 2 ≤ r) (room : 2*r ≤ n) (ha : Final a)
    (p : Pair (k+1) r G H) (s phi : ℝ) :
    (avg (layer r (ground a)) fun X => (primed k r a G H s phi X)^2) ≤
      law (upWeight k r) (rate n r) (mean r (ind G))
        (offMean r a H) (lastMean r a H) s phi := by
  have h := loss (A := upWeight k r) (h := offMean r a H) (p := lastMean r a H)
    (s := s) (phi := phi) (upper_chain ha (by omega : 1 ≤ r) room p.shifted).1
    (by unfold rate; positivity : 0 ≤ rate n r)
  rw [← upper_mean a (by omega) room G,← avg_mix a room G H] at h
  refine le_trans (avg_mono fun X hx => ?_) h
  rw [primed_mix]
  exact jensen (conditional_chain ha hr p hx) _ _ _ _

#print axioms primed_mean
#print axioms primed_mix
#print axioms primed_square
end Erdos1020.Slice.Ordered.Sections
