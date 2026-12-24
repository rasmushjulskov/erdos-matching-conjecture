import Erdos1020General.OuterDraw

/-! Use common units on the two layers. Only the positive-count loss
changes when a different mark is omitted. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i : Fin n} {s : ℕ}

def W (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (1-lowerFail m r)*avg (layer r X) (ind G)+lowerFail m r*avg (layer (r-1) X) H

def debt (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  deficit m r (T.card-r+1) (M.erase i) G H

def markMean (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  avg M fun i => atMark m r M T G H i X

def barDebt (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  avg M fun i => debt m r M T G H i X

theorem mark_ne (p : Frame m r M T) : M.Nonempty :=
  card_pos.mp (by rw [p.size]; exact lt_of_lt_of_le (by decide) p.hm)

theorem one_avoid (p : Frame m r M T) (hi : i ∈ M) :
    avoid r (M.erase i).card (T.card-r+1) = failure m r ∧
    avoid (r-1) (M.erase i).card (T.card-r+1) = lowerFail m r := by
  have h := p.after.2
  have t := p.hm
  have u := p.size
  rw [avoid,avoid,card_erase_of_mem hi,show M.card-1+(T.card-r+1)=m*r-1 by omega]
  exact p.before

theorem decompose (p : Frame m r M T) (hi : i ∈ M) (X : Row n) (G : Family n) (H : Row n → ℝ) :
    atMark m r M T G H i X = price m r + W m r G H X-debt m r M T G H i X := by
  have hr := p.hr
  have v := price_eq p.hm (show 2 ≤ r by omega)
  rw [atMark,field,draw,draw,(one_avoid p hi).1,(one_avoid p hi).2,debt,
    normalized p.hm (by omega),W]
  linarith only [v,congrArg (· * avg (layer r X) (ind G)) v]

theorem bar_eq (p : Frame m r M T) (X : Row n) (G : Family n) (H : Row n → ℝ) :
    markMean m r M T G H X = price m r+W m r G H X-barDebt m r M T G H X := by
  unfold markMean barDebt
  rw [avg_congr fun i hi => decompose p hi X G H,avg_sub,avg_const (mark_ne p)]

theorem full (hx : X ∈ layer r T) (f : Row n → ℝ) : avg (layer r X) f = f X := by
  have a := (mem_powersetCard.mp hx).2
  rw [← a,layer,powersetCard_self]
  simp [avg]

theorem W_mean (ht : r ≤ T.card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    avg (layer r T) (W m r G H) = W m r G H T := by
  unfold W
  rw [avg_add,avg_mul_left,avg_mul_left,avg_inc_marginal ht le_rfl,
    avg_inc_marginal ht (Nat.sub_le r 1)]

theorem W_cap (p : Frame m r M T) (o : Pair (m+1) r G H) :
    W m r G H T ≤ mass m r G H T := by
  have h := p.room
  have hr := p.hr
  rw [W,gain_mean (by omega)]
  linarith only [mul_nonneg (sub_nonneg.mpr (lower_drop p.hm (by omega : 2 ≤ r)))
    (sub_nonneg.mpr (p.lower_mean o))]

theorem W_range (p : Frame m r M T) (o : Pair (m+1) r G H) (hx : X ∈ layer r T) :
    0 ≤ W m r G H X ∧ W m r G H X ≤ ind G X := by
  have hr := p.hr
  have e := lower_pos p.hm (by omega : 2 ≤ r)
  have f := lower_lt p.hm (by omega : 2 ≤ r)
  have l := o.lift (by omega) (in_space hx)
  rw [W,full hx]
  change 0 ≤ (1-lowerFail m r)*ind G X+lowerFail m r*nested (r-1) H X ∧
    (1-lowerFail m r)*ind G X+lowerFail m r*nested (r-1) H X ≤ ind G X
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr f.le) (ind_range G X).1)
    (mul_nonneg e.le l.1),by linarith only [mul_le_mul_of_nonneg_left l.2 e.le]⟩

theorem price_div {α : Type*} (D : Finset α) (f : α → ℝ) (a : ℝ) :
    (avg D fun i => f i/a) = avg D f/a := by rw [avg,avg,← sum_div,div_right_comm]

theorem slack_mean (m r : ℕ) (room : s+r ≤ T.card) (f : Row n → ℝ) :
    avg (layer s T) (slack m r T f) = (price m r-avg (layer r T) f)/xParam m := by
  unfold slack K
  rw [price_div,avg_sub,avg_const (powersetCard_nonempty.mpr (by omega : s ≤ T.card)),
    avg_disj_marginal T s r room]

theorem mean_debt (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    avg (layer r T) (debt m r M T G H i) = debt m r M T G H i T := by
  have h := p.room
  have hr := p.hr
  unfold debt
  rw [avg_congr fun X _ => normalized (M := M.erase i) (p := T.card-r+1)
    (T := X) (G := G) (H := H) p.hm (show 2 ≤ r by omega)]
  simp only [normalized p.hm (show 2 ≤ r by omega),loss,avg_add,avg_mul_left,
    hits_marginal le_rfl (show r ≤ T.card by omega),
    hits_marginal (Nat.sub_le r 1) (show r ≤ T.card by omega)]

#print axioms decompose
#print axioms bar_eq
#print axioms W_mean
#print axioms W_cap
#print axioms W_range
#print axioms slack_mean
#print axioms mean_debt
end Erdos1020.Slice.Traces.Outer
