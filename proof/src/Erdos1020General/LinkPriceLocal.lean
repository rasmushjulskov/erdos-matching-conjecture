import Erdos1020General.LinkPriceLine
import Erdos1020General.LinkPriceOffer
import Erdos1020General.LinkPriceNoise

/-! Average the shifted secant at a fixed parent. The two correction
terms now have weights in [0,1] and are ready for Cauchy. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

theorem local_line {α : Type*} {S : Finset α} (ne : S.Nonempty)
    {C B W a₀ q z l A k : ℝ} {P Q : ℝ → ℝ} {t F v w y b D m₀ V E : ℝ}
    (g : Quote C B W a₀ q z l A k P Q) (t0 : 0 < t) (h : 0 ≤ F ∧ F ≤ 1) (u : l*w = v+q)
    (L U d N : α → ℝ) (lx : avg S L = y) (ux : avg S U = v)
    (me : v = D+y+b) (cov : t*pairCov S L U = l*m₀*(V+E))
    (fd : ∀ i, d i = (1+t)*y-t*L i)
    (cap : ∀ i ∈ S, 0 < F → 0 ≤ U i ∧ U i+q ≤ C+B*w)
    (eq : ∀ i ∈ S, D+q+d i = t*(w-(U i+q))+N i) :
    F*Low.Curve.income l (m₀*V) P Q w + F*(1-Low.Curve.retained l P Q w)*b +
      l*m₀*(F*Q w)*E + (avg S fun i => F*d i*max 0 (1-P (U i+q))) ≤
    F*(v+q)+ k*max 0 (-(D+q))*(F*v) + k/(4*t)*(avg S fun i => (N i)^2) := by
  have a := avg_mono fun i hi => line_cost g t0 h u (cap i hi) (eq i hi)
  rw [avg_add,avg_add,avg_add,avg_mul_left _ (k*max ..),avg_mul_left _ (k/(4*t)),
    avg_mul_left _ F U,ux] at a
  have e := income_line P Q u me cov
  have r := congrArg (fun x => F*x) e
  have j := unpriced_avg ne L lx F (D+q) t
  have i := line_avg ne L U lx ux F (D+q) t (Low.Curve.retained l P Q w) (Q w)
  simp only [fd] at a ⊢
  linarith only [a,r,j,i]

namespace Offer
variable (b : Offer m r)

def before (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  avg (ground a \ Y) fun i => part a H Y*flow m r a G H (insert i Y) Y *
    max 0 (1-b.P (U m r a G H (insert i Y)+b.q))

def extra (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  (projected m r a G H Y -
    xParam m*rate n r*linearOff m r a G H Y*deltaZ m r a G H Y)*b.tilt a G H Y

def shiftCost (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  b.k*max 0 (-(Peak.center m r a G H + b.q))

theorem local_price (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    {Y : Row n} (hy : Y ∈ parents r a) :
    b.earned a G H Y + b.drop a G H Y*bar m r a G H Y +
      lam m r*gain m r*b.k*b.extra a G H Y + b.before a G H Y ≤
      part a H Y*(zed m r a G H Y+b.q) + b.shiftCost a G H*(part a H Y*zed m r a G H Y) +
      b.k/(4*duration m r)*noiseAvg m r a G H Y := by
  have hr := p.hr
  have h := Peak.room p a
  have t : 1 ≤ r-1 := by omega
  have ne := outside_nonempty t (by omega) hy
  have c := response_id p hy G H
  rw [response,condCov,add_sub_assoc] at c
  have d := local_line ne b.price (duration_pos p.hm p.hr)
    (show 0 ≤ part a H Y ∧ part a H Y ≤ 1 from o.range _) (w_id p a G H b.q Y)
    _ _ (fun i => flow m r a G H (insert i Y) Y) (fun i => noise m r a G H (insert i Y) Y)
    (linear_avg p hy G H) (zed_avg p hy G H) (mean_eq p hy G H) c (fun _ => rfl)
    (fun _ hi e => ⟨U_pos p o ls e hi,insert_cap p o ls hy e hi b.cap b.q0⟩)
    (fun _ hi => flow_insert p (extended t hy hi) hy G H b.q)
  have e : lam m r*gain m r*b.k*b.extra a G H Y =
      lam m r*gain m r*(part a H Y*b.Q (w m r a G H b.q Y)) *
        (projected m r a G H Y-xParam m*rate n r*linearOff m r a G H Y*deltaZ m r a G H Y) := by
    rw [← b.tilt_eq]
    unfold extra
    ring
  rw [e]
  exact d

#print axioms local_price
end Offer
end Erdos1020.Slice.LinkPrice
