import Erdos1020General.MarkSite

/-! Charges at a fixed mark and at a fixed exterior label.
In the latter case the unit is kap times eta in the paper. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i : Fin n}

def singleCharge (m r : ℕ) (u v : ℝ) :=
  paidUpper m r * feeTop m r * u + lowerDebit m r * feeLow m r * v

def offUnit (m r : ℕ) := lowerFail (m+1) r / (((m:ℝ)+1)*lowWeight (m+1) r)
def offGain (m r : ℕ) (u v : ℝ) :=
  upWeight m r*u+lowWeight m r*(1-xParam m*(1/(r:ℝ)))*v
def offCost (m r : ℕ) (u v : ℝ) :=
  offUnit m r*(1-lowWeight m r*xParam m*(1/(r:ℝ))-offGain m r u v)

theorem Frame.single_charge (p : Frame m r M T) (u v : ℝ) :
    singleCharge m r u v =
      upperDebit m r * (chance r M.card T.card 1 * u) +
      lowerDebit m r * (chance (r-1) M.card T.card 1 * v) := by
  have hr := p.hr
  rw [singleCharge,feeTop,feeLow,p.singles.1,p.singles.2,← debit_eq p.hm (by omega)]
  ring

theorem single_charge_nn (p : Frame m r M T) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ singleCharge m r u v := by
  have hr := p.hr
  have a := debit_pos p.hm (show 2 ≤ r by omega)
  rw [p.single_charge]
  exact add_nonneg (mul_nonneg a.1.le (mul_nonneg (chance_nn _ _ _ _) hu))
    (mul_nonneg a.2.1.le (mul_nonneg (chance_nn _ _ _ _) hv))

theorem Frame.mark_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ M) :
    singleCharge m r (lastCost r i (ind G) T) (lastCost (r-1) i H T) ≤
      markScale n m r*(pointCap m r G H-label m r G H i) := by
  have hr := p.hr
  have a := debit_pos p.hm (show 2 ≤ r by omega)
  rw [p.single_charge,markScale,mul_comm (kap _ _),mul_assoc,p.point_budget]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (p.mark_part (ind_range G) (by omega : 1 ≤ r) hi) a.1.le)
    (mul_le_mul_of_nonneg_left (p.mark_part o.range (by omega : 1 ≤ r-1) hi) a.2.1.le))
    (le_of_eq ?_)
  ring

theorem Frame.off_rates (p : Frame m r M T) :
    upperDebit m r * (avoid r M.card T.card * ((r:ℝ)/T.card)) =
      offUnit m r * upWeight m r ∧
    lowerDebit m r * (avoid (r-1) M.card T.card * (((r-1:ℕ):ℝ)/T.card)) =
      offUnit m r * (lowWeight m r*(1-xParam m*(1/(r:ℝ)))) := by
  have hr := p.hr
  have hm := p.hm
  have b : 2 ≤ m+1 := by omega
  have z : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [p.old.1,p.old.2,fail_eq b (by omega),p.pop,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,upperDebit,lowerDebit,offUnit]
  constructor <;> field_simp

theorem Frame.off_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ T) :
    offCost m r (link r (ind G) T i) (link (r-1) H T i) +
      singleCharge m r (hitCost r M (ind G) T i) (hitCost (r-1) M H T i) ≤
      kap n r*(pointCap m r G H-label m r G H i) := by
  have h := p.room
  have hr := p.hr
  have a := debit_pos p.hm (show 2 ≤ r by omega)
  have e := p.ordinary_part (ind_range G) (by omega : 2 ≤ r) (by omega) hi
  have f := p.ordinary_part o.range (by omega : 2 ≤ r-1) (by omega) hi
  rw [p.point_budget,p.single_charge]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left e a.1.le)
    (mul_le_mul_of_nonneg_left f a.2.1.le))
  rw [mul_add,mul_add,← mul_assoc (avoid _ _ _),← mul_assoc (avoid _ _ _),
    ← mul_assoc (upperDebit m r) (avoid _ _ _ * _),← mul_assoc (lowerDebit m r) (avoid _ _ _ * _),
    p.off_rates.1,p.off_rates.2]
  unfold offCost offGain upWeight
  ring

#print axioms Frame.mark_charge
#print axioms Frame.off_rates
#print axioms Frame.off_charge
end Erdos1020.Slice.Traces
