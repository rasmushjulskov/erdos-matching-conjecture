import Erdos1020General.LinkPricePairing
import Erdos1020General.LinkPriceProduct
import Erdos1020General.LinkPriceRevenue

/-! The two signed terms in the summed price. Bound the mean lost
retention using LF itself. The slope pairs with a centred product,
so its cost includes the full density factor. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {s l₀ S J L₂ σ : ℝ}

theorem mass_range (o : Pair (m+1) r G H) (a : Fin n) :
    0 ≤ lastMean r a H ∧ lastMean r a H ≤ 1 :=
  avg_range fun i _ => o.range (insert a i)

theorem shift_drop {l s A k p q L d u : ℝ} (hl : 0 < l) (hu : l ≤ 1) (ha : 0 < A)
    (hk : 0 ≤ k) (hp : 0 ≤ p) (e : k*(1/A-q) ≤ s^2) (hL : L ≤ p*(l/A-q))
    (h : l*d ≤ k*(L+(1-l)*q*p)) (u0 : 0 ≤ u) :
    d ≤ p*s^2 ∧ k*u*L ≤ p*s^2*u := by
  have t := mul_le_mul_of_nonneg_left hL hk
  have z := mul_le_mul_of_nonneg_left e hp
  constructor
  · apply (mul_le_mul_iff_right₀ hl).mp
    rw [div_eq_mul_one_div l A] at t
    linarith only [t,h,mul_le_mul_of_nonneg_left z hl.le]
  have g : k*L ≤ p*s^2 := by
    have j := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu ha.le) (mul_nonneg hp hk)
    linarith only [t,z,j]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right g u0

theorem lam₂_nonneg (p : Frame m r M T) (a : Fin n) : 0 ≤ lam₂ m r := by
  rw [← second_factor p a]
  exact Peak.factor_nn ..

namespace Offer
variable (b : Offer m r) (p : Frame m r M T) (o : Pair (m+1) r G H)
include p o

theorem drop_bound (ls : LSStatement m r) (a : Fin n) (hs : 0 ≤ σ)
    (sc : b.k*(1/b.A-b.q) ≤ σ^2) (under : LF m r a G H ≤ lastMean r a H*(lam m r/b.A-b.q))
    (l₂ : lam₂ m r ≤ L₂) :
    let t := lastMean r a H
    b.shiftCost a G H*LF m r a G H ≤ t*σ^2*max 0 (-(Peak.center m r a G H+b.q)) ∧
    -(xParam m*σ*Real.sqrt (t*(L₂*Peak.cost m r G H))) ≤
      dot (parents r a) (b.drop a G H) (bar m r a G H) := by
  obtain ⟨d,h⟩ := shift_drop (lam_pos p.hm p.hr) (lam_lt m p.hr).le b.price.pos b.price.rate
    (mass_range o a).1 sc under (b.drop_avg p o ls a) (le_max_left 0 (-(Peak.center m r a G H+b.q)))
  refine ⟨h,?_⟩
  have x := x_pos p.hm
  have z := cost_nn p G H a
  have u := (residual_bounds p a G H).2.1.trans
    (mul_le_mul_of_nonneg_right l₂ (mul_nonneg (sq_nonneg _) z))
  have g := drop_pair u hs (fun Y hy => (b.drop_cap p o ls hy).1) d
  rw [comm]
  apply le_trans _ g
  apply le_of_eq
  have e : lastMean r a H*(L₂*(xParam m^2*Peak.cost m r G H)) =
      xParam m^2*(lastMean r a H*(L₂*Peak.cost m r G H)) := by ring
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq x.le]
  ring

theorem extra_bound (a : Fin n) (hi : (lowWeight (m+1) r)⁻¹ ≤ 8/5*offLevel m r a G H)
    (ds : offLevel m r a G H^4 ≤ 28/5*s^2)
    (hS : 0 ≤ S) (rs : (1-2*(1/(r:ℝ)))/gap2 m r*s^2 ≤ S^2) :
    let t := lastMean r a H
    let V := energyOff m r a G H + xParam m^2*Peak.cost m r G H
    (-(xParam m*(S*Real.sqrt t*(1-t/2)+rate n r*V)) ≤ avg (parents r a) (b.extra a G H)) := by
  have room := Peak.room p a
  have hr := p.hr
  have x := x_pos p.hm
  have h := rate_pos (by omega) p.within
  obtain ⟨z,u⟩ := project_bound p o a hi ds
  have v := u.trans (show _ ≤ (xParam m*S)^2 by
    rw [mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_left rs (sq_nonneg _))
  have av : avg (parents r a) (b.tilt a G H) ≤ lastMean r a H :=
    avg_mono fun Y _ => (b.tilt_cap o a Y).2
  have e := centered_pair (powersetCard_nonempty.mpr (by omega : r-1-1 ≤ (ground a).card))
    z v (mul_nonneg x.le hS) (fun Y _ => b.tilt_prob o a Y) av (mass_range o a).2
  have c := mul_le_mul_of_nonneg_left (correction p a G H (W := b.tilt a G H)
    (fun Y _ => b.tilt_prob o a Y)) (mul_nonneg x.le h.le)
  have f : avg (parents r a) (b.extra a G H) =
      dot (parents r a) (projected m r a G H) (b.tilt a G H) -
      xParam m*rate n r*(avg (parents r a) (fun Y =>
        linearOff m r a G H Y * deltaZ m r a G H Y * b.tilt a G H Y)) := by
    rw [dot,← avg_mul_left,← avg_sub]
    exact avg_congr fun Y _ => by unfold extra; ring
  dsimp only at c ⊢
  rw [f]
  linarith only [e,c]

#print axioms drop_bound
#print axioms extra_bound
end Offer
end Erdos1020.Slice.LinkPrice
