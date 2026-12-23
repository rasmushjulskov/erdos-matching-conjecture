import Erdos1020General.OuterFirst
import Erdos1020General.OuterEnergy
import Erdos1020General.TraceSelected

/-! A one-point bound on the centred coefficients. The hypothesis on the smaller rank is used only in the selected link inequality. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j : Fin n} {s : ℕ} {f : Row n → ℝ}

theorem one_omit (p : Frame m r M T) (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hi : i ∈ T)
    (hs : 2 ≤ s) (le : s ≤ r) :
    single s M f (T.erase i) ≤ (1+xParam m)*single s M f T := by
  have x := x_pos p.hm
  have u := single_omit h hi hs M
  have a : 1-((r-1:ℕ):ℝ)/T.card ≤ 1-((s-1:ℕ):ℝ)/T.card :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right le 1)
      (by positivity)) _
  have v := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right a (block_range h M (T.erase i) s 1).1).trans u)
    (by positivity : 0 ≤ 1+xParam m)
  rwa [← mul_assoc,p.omission.1,one_mul] at v

theorem penalty_nonneg (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 ≤ penalty m r := by
  have f : failure m r ≤ lowerFail m r := by
    rw [fail_eq hm hr]
    exact mul_le_of_le_one_left (lower_pos hm hr).le (sub_le_self _ (by positivity))
  exact div_nonneg (sub_nonneg.mpr (f.trans (lower_lt hm hr).le)) (failure_pos hm hr).le

def ticket (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  (1+xParam m)*(1-lowerFail (m+1) r)*
    (penalty (m+1) (r-1)*single r M (ind G) T+single (r-1) M H T)

theorem one_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ T)
    (ls : LSStatement (m+1) (r-1)) :
    (1-lowerFail (m+1) r)*link r (ind G) T i+lowerFail (m+1) r*link (r-1) H T i ≤
      ticket m r M T G H := by
  have hm := p.hm
  have hr := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have pos : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  apply (reweight (lower_lt k t) (lower_mono k t (Nat.sub_le r 1)) pos
      (p.selected o ls _ hi)).trans
  have a := mul_le_mul_of_nonneg_left (one_omit p (ind_range G) hi (by omega : 2 ≤ r) le_rfl)
    (penalty_nonneg k t)
  have v := add_le_add a (one_omit p o.range hi t (Nat.sub_le r 1))
  rw [ticket]
  linarith only [mul_le_mul_of_nonneg_left v (sub_pos.mpr (lower_lt k (by omega : 2 ≤ r))).le]

theorem bar_link (p : Frame m r M T) (o : Pair (m+1) r G H) (hj : j ∈ T)
    (ls : LSStatement (m+1) (r-1)) :
    link r (markMean m r M T G H) T j ≤ price m r + ticket m r M T G H := by
  obtain ⟨i,b⟩ := p.first
  have h := p.room
  have e : (layer (r-1) (T.erase j)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_erase_of_mem hj]; omega)
  apply le_trans _ (add_le_add le_rfl ((W_link p o b hj).trans (one_charge p o b.mem ls)))
  rw [link,link,← avg_const e (price m r),← avg_add]
  refine avg_mono fun Y _ => ?_
  rw [bar_eq p]
  exact sub_le_self _ (bar_nonneg p o _)

theorem label_cap (p : Frame m r M T) (o : Pair (m+1) r G H) (hj : j ∈ T)
    (ls : LSStatement (m+1) (r-1)) (pos : 0 < delta m r M T G H T) :
    labelVal m r M T G H j ≤ inflation T.card r *
      (ticket m r M T G H+xParam m*shiftAvg m r M T G H)/(R r*delta m r M T G H T) := by
  have h := p.room
  have hr := p.hr
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (inflation_pos (by omega : 1 ≤ r) (by omega : r < T.card)).le) (mul_pos (Rpos hr) pos).le
  rw [bar_eq p T]
  linarith only [bar_link p o hj ls,shift_avg p G H]

#print axioms one_omit
#print axioms penalty_nonneg
#print axioms one_charge
#print axioms bar_link
#print axioms label_cap
end Erdos1020.Slice.Traces.Outer
