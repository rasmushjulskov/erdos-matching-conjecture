import Erdos1020General.LinkPriceDelete
import Erdos1020General.LinkPriceLocal

/-! Sum the parent inequalities. The monotone deletion term has a
favorable sign and the mean of the slack is exactly LF. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
namespace Offer
variable (b : Offer m r)

theorem before_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H)
    (h : Left univ (scaled m r G H)) (a : Fin n) :
    0 ≤ avg (parents r a) (b.before a G H) :=
  flow_weighted p o h (F := fun X => max 0 (1-b.P (U m r a G H X+b.q)))
    (fun _ => le_max_left ..) a

theorem summed (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (h : Left univ (scaled m r G H)) (a : Fin n) :
    let S := parents r a
    let L := LF m r a G H
    (avg S (b.earned a G H)) + dot S (b.drop a G H) (bar m r a G H) +
      lam m r*gain m r*b.k*avg S (b.extra a G H) ≤
    L + lastMean r a H*b.q + b.shiftCost a G H*L +
      b.k*noiseRate (lam m r)*(xParam m^2*Peak.cost m r G H) := by
  have v := avg_mono fun Y hy => b.local_price p o ls (a := a) (Y := Y) hy
  rw [avg_add,avg_add,avg_add,avg_mul_left,avg_add,avg_add,avg_mul_left,avg_mul_left] at v
  have u := (le_add_of_nonneg_right (b.before_nonneg p o h a)).trans v
  have e : (avg (parents r a) fun Y => part a H Y*(zed m r a G H Y+b.q)) =
      LF m r a G H+lastMean r a H*b.q := by
    simp only [mul_add,avg_add,avg_mul_right]
    rfl
  rw [e] at u
  exact u.trans (add_le_add le_rfl (noise_bound p a G H b.price.rate))

theorem revenue (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (h : Left univ (scaled m r G H)) (a : Fin n) :
    let S := parents r a
    let L := LF m r a G H
    let u := lastMean r a H
    u*(lam m r/b.A-b.q) + dot S (b.drop a G H) (bar m r a G H) +
      lam m r*gain m r*b.k*avg S (b.extra a G H) ≤
    L + b.shiftCost a G H*L + lam m r*b.k*b.priceGap a G H*u +
      b.shortRate*loss m r a G H b.z +
      b.k*noiseRate (lam m r)*(xParam m^2*Peak.cost m r G H) := by
  have u := b.summed p o ls h a
  have v := b.guaranteed p o ls a
  dsimp only at u ⊢
  linarith only [u,v]

#print axioms summed
#print axioms revenue
end Offer
end Erdos1020.Slice.LinkPrice
