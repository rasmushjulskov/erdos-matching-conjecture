import Erdos1020General.PeakPayments

/-! A square majorant on missing upper rows and the total cost of parent failures. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {q : ℝ}

def U (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  part a (slack m r G H)

def center (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  avgSlack m r G H + shift m r G H a

def need (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  avg (layer (r-1) (ground a)) (neg (U m r a G H))

def radius (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  xParam m * Real.sqrt (cost m r G H)

def penalty (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  (1061/1000+xParam m) * radius m r G H

theorem need_nn (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    0 ≤ need m r a G H :=
  Draw.nonneg_average _ (fun _ _ => le_max_right _ _)

theorem cost_nn (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (a : Fin n) :
    0 ≤ cost m r G H :=
  nonneg_of_mul_nonneg_right ((EMC.Spec.nonneg ..).trans (free_forms p a G H).1)
    (pow_pos (x_pos p.hm) _)

theorem radius_sq (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (a : Fin n) :
    radius m r G H ^ 2 = xParam m ^ 2 * cost m r G H := by
  rw [radius,mul_pow,Real.sq_sqrt (cost_nn p G H a)]

theorem radius_nn (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    0 ≤ radius m r G H := mul_nonneg (x_pos p.hm).le (Real.sqrt_nonneg _)

theorem penalty_nn (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    0 ≤ penalty m r G H :=
  mul_nonneg (add_nonneg (by norm_num) (x_pos p.hm).le) (radius_nn p G H)

theorem upper_fee (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (a : Fin n) (k : ℝ) :
    (2*k+center m r a G H) * need m r a G H ≤
      work (layer (r-1) (ground a)) (U m r a G H) (center m r a G H) +
        k^2 * failure r a (ind G) := by
  have hr := p.hr
  have ne : (layer (r-1) (ground a)).Nonempty :=
    powersetCard_nonempty.mpr (by have := room p a; omega)
  let N := neg (U m r a G H)
  have f (Y) (_ : Y ∈ layer (r-1) (ground a)) :
      2*k*N Y ≤ N Y*N Y + k^2*(1-part a (ind G) Y) := by
    by_cases h : insert a Y ∈ G
    · have u := (o.localizes p.hm (by omega) p.ground ls _ h).1
      have z : N Y = 0 := max_eq_right (neg_nonpos.mpr u)
      simp [z,part,ind,h]
    simp only [part,ind,h,↓reduceIte,sub_zero,mul_one]
    nlinarith only [sq_nonneg (k-N Y)]
  have l := avg_mono f
  simp only [avg_add,avg_mul_left,avg_sub,avg_const ne] at l
  unfold work need failure dot
  unfold N at l
  linarith only [l]

theorem parent_fee (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (h : 0 ≤ center m r a G H) (hq : 0 ≤ q)
    (le : charge (ground a) (r-1) (minus m r a G H) ≤ q * lowerPrice m r) :
    work (layer (r-1) (ground a)) (U m r a G H) (center m r a G H) ≤
      (Real.sqrt (q*lowerPrice m r*failure (r-1) a H) + penalty m r G H)^2 := by
  have hr := p.hr
  have sy := room p a
  have t : 1 ≤ r-1 := by omega
  have ht : r-1 < (ground a).card := by omega
  have nn := failure_nn a (r-1) t ((Nat.sub_le ..).trans p.within.le) (fun X => (o.range X).2)
  have s := free_forms p a G H
  have y := radius_nn p G H
  have xp := x_pos p.hm
  have b := lowerPrice_pos p
  have z : lin (minus m r a G H) (ground a) = 0 := coord_sum (by omega) sy.le _
  have f (Y) (hy : Y ∈ layer (r-1) (ground a)) :
      U m r a G H Y = center m r a G H + lin (minus m r a G H) Y +
        residue r a (scaled m r G H) Y := on_field p G H hy
  rw [penalty,add_mul,← add_assoc]
  refine (north p o ls a).work_bound t ht z f h (Real.sqrt_nonneg _) (by positivity)
    (by positivity) ?_ ?_ ?_
  · rw [Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right le nn
  · rw [mul_pow,radius_sq p G H a]
    have w := mul_nonneg (sq_nonneg (xParam m)) (cost_nn p G H a)
    linarith only [s.2.1,w]
  rw [mul_pow,radius_sq p G H a]
  exact s.2.2

#print axioms upper_fee
#print axioms parent_fee
end Erdos1020.Slice.Traces.Peak
