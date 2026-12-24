import Erdos1020General.PeakLinks

/-! Orthogonality and the sum of squares identity on a free section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ} {u : Fin n → ℝ} {f g : Row n → ℝ}

theorem vanish (ht : 1 ≤ t) (h : Van S t 2 f) (c : Fin n → ℝ) :
    dot (layer t S) f (lin c) = 0 := by
  rw [dot,← link_lin ht]
  apply sum_eq_zero
  intro i hi
  have z := h {i} (singleton_subset_iff.mpr hi) (by simp)
  have e : avg (layer t S) (fun X => f X * atLabel i X) = 0 := by
    simpa only [dot,inc,singleton_subset_iff,atLabel] using z
  rw [← site_avg hi ht,e,mul_zero]

theorem lin_dot (ht : 1 ≤ t) (h : t < S.card) (z : lin u S = 0) (c : Fin n → ℝ) :
    dot (layer t S) (lin u) (lin c) =
      kap S.card t * ∑ i ∈ S, u i * c i := by
  have hs : (t:ℝ) < S.card := by exact_mod_cast h
  have e : (0:ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have b : (1:ℝ) < S.card := by exact_mod_cast (by omega : 1 < S.card)
  have a0 : (S.card:ℝ)-1 ≠ 0 := by linarith
  rw [dot,← link_lin ht,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [link_coord ht h hi z,kap]
  field_simp

theorem lin_var (ht : 1 ≤ t) (h : t < S.card) (z : lin u S = 0) :
    dot (layer t S) (lin u) (lin u) =
      kap S.card t * ∑ i ∈ S, u i ^ 2 := by simp only [lin_dot ht h z,sq]

theorem lin_form (ht : 1 ≤ t) (h : t < S.card) (f : Row n → ℝ) (z : lin u S = 0) :
    dot (layer t S) f (lin u) = dot (layer t S) (lin (coord t S f)) (lin u) := by
  have d := vanish ht (van_diff ht h f) u
  unfold diff at d
  rw [sub,sub,show dot (layer t S) (fun _ => avg (layer t S) f) (lin u) = 0 by
    rw [dot,avg_mul_left,restricted_lin _ h.le,z,mul_zero,mul_zero]] at d
  linarith

theorem splitting (ht : 1 ≤ t) (h : t < S.card) (f : Row n → ℝ) :
    dot (layer t S) (diff t S f) (diff t S f) =
      dot (layer t S) f f - (avg (layer t S) f)^2 -
        dot (layer t S) (lin (coord t S f)) (lin (coord t S f)) := by
  let L := lin (coord t S f)
  let a := avg (layer t S) f
  have av : avg (layer t S) L = 0 := by
    rw [show L = lin _ from rfl,restricted_lin _ h.le,coord_sum ht h.le,mul_zero]
  have z : dot (layer t S) f L = dot (layer t S) L L :=
    lin_form ht h f (coord_sum ht h.le f)
  have e : ∀ X, diff t S f X * diff t S f X =
      f X*f X + a^2 + L X*L X - 2*a*f X - 2*(f X*L X) + 2*a*L X := by
    intro X
    change (f X-a-L X)*(f X-a-L X) = _
    ring
  change _ = _ - a^2 - dot (layer t S) L L
  unfold dot at z ⊢
  simp only [e,avg_add,avg_sub,avg_mul_left,avg_const (powersetCard_nonempty.mpr h.le),av,z]
  change _ + _ + _ - 2*a*a - _ + _ = _
  ring

theorem diff_best (ht : 1 ≤ t) (h : t < S.card) (f : Row n → ℝ)
    (_z : lin u S = 0) (a : ℝ) :
    dot (layer t S) (diff t S f) (diff t S f) ≤
      avg (layer t S) (fun X => (f X-a-lin u X)^2) := by
  let d := diff t S f
  have ed : avg (layer t S) d = 0 := (van_diff ht h f).mean (by omega)
  have hu := vanish ht (van_diff ht h f) u
  have hv := vanish ht (van_diff ht h f) (coord t S f)
  have er : avg (layer t S) (fun X => d X * (f X-a-lin u X)) =
      dot (layer t S) d d := by
    have e (X) : d X * (f X-a-lin u X) = d X*d X + d X * (avg (layer t S) f - a) +
        d X * lin (coord t S f) X - d X * lin u X := by
      unfold d diff
      ring
    simp_rw [e,avg_sub,avg_add,avg_mul_right,ed,zero_mul,add_zero]
    change dot _ d d + dot _ (diff t S f) (lin _) - dot _ (diff t S f) (lin u) = _
    rw [hu,hv,add_zero,sub_zero]
  have e : ∀ X ∈ layer t S, 2 * (d X * (f X-a-lin u X)) - d X*d X ≤
      (f X-a-lin u X)^2 :=
    fun X _ => by nlinarith only [sq_nonneg (f X-a-lin u X-d X)]
  have w := avg_mono e
  rw [avg_sub,avg_mul_left,er] at w
  change 2*dot _ d d - dot _ d d ≤ _ at w
  change dot (layer t S) d d ≤ _
  linarith

#print axioms vanish
#print axioms lin_var
#print axioms splitting
#print axioms diff_best
end Erdos1020.Slice.Traces.Peak
