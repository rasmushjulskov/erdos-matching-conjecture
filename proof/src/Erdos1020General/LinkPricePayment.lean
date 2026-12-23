import Erdos1020General.LinkPriceErrors

/-! Payment on the last section. The deficit in global linear
variance is separated from the price of refitting the free projection. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

def missing (m r : ℕ) (G : Family n) (H : Row n → ℝ) (V : ℝ) :=
  max 0 (V-energy m r G H)

def reserve (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (V : ℝ) :=
  max 0 (chi m r a G H-V)

theorem refit {K ρ W V v u c : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ ρ) (hs : W ≤ K*V)
    (h : v+ρ*(v-c) ≤ u) :
    max 0 (W-K*u) ≤ K*((1+ρ)*max 0 (V-v)+ρ*max 0 (c-V)) := by
  apply max_le (by positivity)
  have f := mul_le_mul_of_nonneg_left (le_max_right 0 (V-v)) (add_nonneg zero_le_one hr)
  have g := mul_le_mul_of_nonneg_left (le_max_right 0 (c-V)) hr
  have b : V-u ≤ (1+ρ)*max 0 (V-v)+ρ*max 0 (c-V) := by linarith only [h,f,g]
  exact (sub_le_sub hs le_rfl).trans (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left b hk)

def terms (x ρ l K k a p V C J S σ L₂ : ℝ) :=
  σ*Real.sqrt (p*(L₂*C)) + (1-a*l*k)*p*J + x*k*noiseRate l*C +
    l*K*k*(S*Real.sqrt p*(1-p/2)+ρ*(V+x^2*C))

def costs (x ρ l K k u a p V C J S σ L₂ χ d : ℝ) :=
  p*σ^2*u + l*k*K*p*((1+ρ)*d+ρ*χ) +
    x*terms x ρ l K k a p V C J S σ L₂

namespace Offer

variable (b : Offer m r) (p : Frame m r M T)
include p

theorem gap_le (a : Fin n) (G : Family n) (H : Row n → ℝ)
    {V : ℝ} (v0 : 0 ≤ V) (w0 : b.W ≤ Sections.R r*V) :
    b.priceGap a G H ≤ gain m r*((1+rate n r)*missing m r G H V+rate n r*reserve m r a G H V) :=
  refit ((r_pos p.hr).le.trans (gain_ge p.hm p.hr)) (by unfold rate; positivity)
    (w0.trans (mul_le_mul_of_nonneg_right (gain_ge p.hm p.hr) v0)) (projection p a G H).1

theorem payment (o : Pair (m+1) r G H) (ls : LSStatement m r) (h : Left univ (scaled m r G H))
    (a : Fin n) {σ s S J V L₂ : ℝ} (hs : 0 ≤ σ) (sc : b.k*(1/b.A-b.q) ≤ σ^2)
    (under : LF m r a G H ≤ lastMean r a H*(lam m r/b.A-b.q))
    (l₂ : lam₂ m r ≤ L₂) (v0 : 0 ≤ V) (w₀ : b.W ≤ Sections.R r*V)
    (hi : (lowWeight (m+1) r)⁻¹ ≤ 8/5*offLevel m r a G H)
    (ds : offLevel m r a G H^4 ≤ 28/5*s^2)
    (hS : 0 ≤ S) (rs : (1-2*(1/(r:ℝ)))/gap2 m r*s^2 ≤ S^2)
    (hz : b.z ≤ gap m r/lowWeight (m+1) r*(upWeight m r-offMean r a H))
    (hj : 0 ≤ J) (root : (1-2*(1/(r:ℝ)))*Sections.R r ≤ (4*lowWeight (m+1) r*J)^2) :
    let t := lastMean r a H
    t*(lam m r/b.A-b.q) ≤ LF m r a G H +
      costs (xParam m) (rate n r) (lam m r) (gain m r) b.k
        (max 0 (-(Peak.center m r a G H+b.q))) b.a₀ t (energyOff m r a G H)
        (Peak.cost m r G H) J S σ L₂ (reserve m r a G H V) (missing m r G H V) := by
  have v := b.revenue p o ls h a
  obtain ⟨f,g⟩ := b.drop_bound p o ls a hs sc under l₂
  have i := b.extra_bound p o a hi ds hS rs
  have l := (lam_pos p.hm p.hr).le
  have k := b.price.rate
  have j := (r_pos p.hr).le.trans (gain_ge p.hm p.hr)
  have z := mul_le_mul_of_nonneg_left i (mul_nonneg (mul_nonneg l j) k)
  have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (b.gap_le p a G H v0 w₀) (mul_nonneg l k)) (mass_range o a).1
  have q := mul_le_mul_of_nonneg_left (shortfall p.hm p.hr p.ground a ls o hz hj root)
    b.price.reserve
  dsimp only [shortRate] at v
  dsimp only [costs,terms]
  linarith only [v,f,g,z,w,q]

#print axioms gap_le
#print axioms payment
end Offer
end Erdos1020.Slice.LinkPrice
