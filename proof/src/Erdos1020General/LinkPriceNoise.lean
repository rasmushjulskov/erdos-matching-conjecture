import Erdos1020General.LinkPriceFlow
import Erdos1020General.LinkPriceCorrection

/-! Exact conditional square of the error in the shifted flow. Its
cost involves both the total residual and the deletion loss. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

def noiseAvg (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  avg (ground a \ Y) (fun i => (noise m r a G H (insert i Y) Y)^2)

def noiseRate (l : ℝ) := l/2+(1-l)/(4*l)

theorem conditional_square {α : Type*} {D : Finset α} (ne : D.Nonempty)
    {f : α → ℝ} {a : ℝ} (e : avg D f = a) (t : ℝ) :
    (avg D fun i => (t*f i-(1+t)*a)^2) =
      t^2*((avg D fun i => f i*f i)-a*a)+a*a := by
  simp only [sub_sq,avg_add,avg_sub,mul_pow,avg_mul_left,avg_mul_right,avg_const ne,e,← sq]
  ring

theorem noise_id (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let f := remainder m r a G H
    let b := bar m r a G H
    let A := dot (children r a) f f
    let B := dot (parents r a) b b
    avg (parents r a) (noiseAvg m r a G H) = duration m r^2*(A-B)+B := by
  have hr := p.hr
  have h := Peak.room p a
  have t : 1 ≤ r-1 := by omega
  have u : r-1 ≤ (ground a).card := by omega
  let f := remainder m r a G H
  let b := bar m r a G H
  have e (Y) (hy : Y ∈ parents r a) :
      noiseAvg m r a G H Y =
        duration m r^2*(parent (r-1) (ground a) (fun X => f X*f X) Y - b Y*b Y)+b Y*b Y := by
    rw [parent_eq t u hy]
    exact conditional_square (outside_nonempty t u hy) (bar_avg p hy G H) _
  dsimp only [dot,parents,children]
  rw [avg_congr e,avg_add,avg_mul_left,avg_sub,parent_avg t u]

theorem noise_rate {l t k M c d : ℝ} (hl : 0 < l) (ht : 0 < t)
    (e : t*(1-l) = l) (hk : 0 ≤ k) (v : d ≤ M) (b : c-d ≤ 2*(1-l)*M) :
    k/(4*t)*(t^2*(c-d)+d) ≤ k*noiseRate l*M := by
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left b
    (sq_nonneg t)) v) (div_nonneg hk (by positivity : 0 ≤ 4*t))).trans
  apply le_of_eq
  have q : t^2*(2*(1-l)*M) = 2*t*l*M := by linear_combination 2*t*M*e
  rw [q,noiseRate]
  field_simp
  linarith only [congrArg (fun x => k*M*x) e]

theorem noise_bound (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    {k : ℝ} (hk : 0 ≤ k) :
    k/(4*duration m r)*avg (parents r a) (noiseAvg m r a G H) ≤
      k*noiseRate (lam m r)*(xParam m^2*Peak.cost m r G H) := by
  have hr := p.hr
  have h := residual_bounds p a G H
  have e := parent_square (by omega : 1 ≤ r-1)
    (by have := Peak.room p a; omega : r-1 ≤ (ground a).card) (remainder m r a G H)
  rw [noise_id p]
  exact noise_rate (lam_pos p.hm hr) (duration_pos p.hm hr)
    (div_mul_cancel₀ _ (sub_pos.mpr (lam_lt m hr)).ne') hk (e.trans h.1) h.2.2

#print axioms noise_id
#print axioms noise_bound
end Erdos1020.Slice.LinkPrice
