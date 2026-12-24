import Erdos1020General.LinkPriceParents
import Erdos1020General.LinkPriceProject
import Erdos1020General.LinkPriceQuote
import Erdos1020General.LinkPriceShort

/-! The two weights used in the insertion estimate. The slope is
normalized only where its upper bound is nonzero. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

structure Offer (m r : ℕ) where
  C : ℝ
  B : ℝ
  W : ℝ
  a₀ : ℝ
  q : ℝ
  z : ℝ
  A : ℝ
  k : ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  q0 : 0 ≤ q
  cap : Cover m r C B
  price : Quote C B W a₀ q z (lam m r) A k P Q

namespace Offer

variable (b : Offer m r)

def keep (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  Low.Curve.retained (lam m r) b.P b.Q (w m r a G H b.q Y)
def tilt (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  part a H Y*b.Q (w m r a G H b.q Y)/b.k
def drop (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  part a H Y*(1-b.keep a G H Y)
def earned (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  part a H Y * Low.Curve.income (lam m r) (gain m r*energyOff m r a G H)
    b.P b.Q (w m r a G H b.q Y)
def shortRate := 1-b.a₀*lam m r*b.k
def priceGap (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  max 0 (b.W-gain m r*energyOff m r a G H)

theorem tilt_cap (o : Pair (m+1) r G H) (a : Fin n) (Y : Row n) :
    0 ≤ b.tilt a G H Y ∧ b.tilt a G H Y ≤ part a H Y := by
  have v := b.price.slopes (w m r a G H b.q Y)
  have f : 0 ≤ part a H Y := (o.range _).1
  refine ⟨div_nonneg (mul_nonneg f v.1) b.price.rate,?_⟩
  rcases b.price.rate.eq_or_lt with h|h
  · rw [tilt,← h,div_zero]
    exact f
  exact (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left v.2 f)

theorem tilt_eq (a : Fin n) (Y : Row n) :
    b.k*b.tilt a G H Y = part a H Y*b.Q (w m r a G H b.q Y) := by
  rcases b.price.rate.eq_or_lt with h|h
  · have v := b.price.slopes (w m r a G H b.q Y)
    rw [← h,zero_mul,le_antisymm (v.2.trans h.ge) v.1,mul_zero]
  exact mul_div_cancel₀ _ h.ne'

theorem tilt_prob (o : Pair (m+1) r G H) (a : Fin n) (Y : Row n) :
    0 ≤ b.tilt a G H Y ∧ b.tilt a G H Y ≤ 1 :=
  ⟨(b.tilt_cap o a Y).1, (b.tilt_cap o a Y).2.trans (o.range _).2⟩

variable (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
include p o ls

theorem drop_cap {Y : Row n} (hy : Y ∈ parents r a) :
    (0 ≤ b.drop a G H Y ∧ b.drop a G H Y ≤ 1) ∧
    lam m r*b.drop a G H Y ≤
      b.k*(part a H Y*zed m r a G H Y+(1-lam m r)*b.q*part a H Y) := by
  have hr : 0 ≤ part a H Y ∧ part a H Y ≤ 1 := o.range _
  rcases hr.1.eq_or_lt with h|h
  · simp [drop,← h]
  have z := zed_pos p o ls hy h
  have w₀ := w_id p a G H b.q Y
  have u := b.price.keep (w m r a G H b.q Y) (by rw [w₀]; linarith only [z])
  refine ⟨⟨mul_nonneg hr.1 (sub_nonneg.mpr u.2.1),
    (mul_le_of_le_one_right hr.1 (sub_le_self 1 u.1)).trans hr.2⟩,?_⟩
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u.2.2 hr.1)
    (lam_pos p.hm p.hr).le).trans_eq
  linear_combination part a H Y*b.k*w₀

theorem drop_avg (a : Fin n) :
    lam m r*avg (parents r a) (b.drop a G H) ≤
      b.k*(LF m r a G H+(1-lam m r)*b.q*lastMean r a H) := by
  have h := avg_mono fun Y hy => (b.drop_cap p o ls (a := a) (Y := Y) hy).2
  rw [avg_mul_left,avg_mul_left,avg_add,avg_mul_left] at h
  exact h

theorem guaranteed (a : Fin n) :
    lastMean r a H*(lam m r/b.A) ≤ avg (parents r a) (b.earned a G H)+
      lam m r*b.k*b.priceGap a G H*lastMean r a H + b.shortRate*loss m r a G H b.z := by
  unfold lastMean loss dot
  rw [← avg_mul_right,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  refine avg_mono fun Y hy => ?_
  have h : 0 ≤ part a H Y := (o.range _).1
  rcases h.eq_or_lt with h|h
  · simp only [earned,← h,zero_mul,mul_zero,add_zero,le_refl]
  have z := zed_pos p o ls hy h
  have e := w_id p a G H b.q Y
  have g := b.price.pay (w m r a G H b.q Y) (by rw [e]; linarith only [z])
    (gain m r*energyOff m r a G H)
  rw [e,show b.q+b.z-(zed m r a G H Y+b.q) = b.z-zed m r a G H Y by ring] at g
  apply (mul_le_mul_of_nonneg_left g h.le).trans_eq
  dsimp only [priceGap,earned,shortRate,zed]
  ring

#print axioms tilt_prob
#print axioms drop_avg
#print axioms guaranteed
end Offer
end Erdos1020.Slice.LinkPrice
