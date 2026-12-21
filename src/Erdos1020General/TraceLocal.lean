import Erdos1020General.TraceRatio

/-! Local comparison off a genuine exterior upper row. Both tests take
place on the same exterior r-slice. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem Frame.deficit_range (p : Frame m r M T) (o : Pair (m+1) r G H) (hm : 15 ≤ m)
    (X : Row n) : 0 ≤ deficit m r (T.card-r) M G H X ∧
      deficit m r (T.card-r) M G H X ≤ 21/10 := by
  have hr := p.hr
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have u := up_nonneg b s
  have v := low_pos b s
  have l := loss_cap (ind_range G) p.order.disjoint
    (by omega : r ≤ T.card-r) (by omega) X
  have t := loss_cap o.range p.order.disjoint
    (by omega : r-1 ≤ T.card-r) (by omega) X
  rw [p.fresh.1,← dOff] at l
  rw [p.fresh.2,← eOff] at t
  unfold deficit charge Score
  refine ⟨div_nonneg (add_nonneg
    (mul_nonneg u (loss_nn (ind_range G) _ _ _ _))
    (mul_nonneg v.le (loss_nn o.range _ _ _ _))) v.le,(div_le_iff₀ v).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_left t v.le,
    weight_sum m r,budget_eq b hr,Weights.third b s,
    mul_le_mul_of_nonneg_left (fee_range hm hr).2 v.le]

theorem K_gain (h : r ≤ (T \ X).card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    K r T (gain m r G H) X =
      (1-lowerFail (m+1) r)*K r T (ind G) X + lowerFail (m+1) r*K (r-1) T H X := by
  unfold K
  exact gain_mean h m G H

theorem K_deficit (m r q : ℕ) (M T X : Row n) (G : Family n) (H : Row n → ℝ) :
    K r T (deficit m r q M G H) X =
      Score m r (K r T (loss r q M (ind G)) X) (K r T (loss (r-1) q M H) X) /
        lowWeight m r := by
  unfold K deficit charge Score
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]

theorem Frame.local_test (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement m r) (hx : X ∈ layer r T) (pos : 0 < gain m r G H X) :
    fee m r + keep m r*K r T (gain m r G H) X ≤
      K r T (deficit m r (T.card-r) M G H) X := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have v := low_pos b s
  have selected : X ∈ G := by
    have e := pos.trans_le (p.gain_range o hx).2
    by_contra miss
    simp [ind,miss] at e
  have score := (o.off_upper b s p.ground ls selected).1
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : r ≤ (T \ X).card := by rw [card_sdiff_of_subset sub,sz]; omega
  have size' : r ≤ Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,sz]
    have room := (off_size b s p.ground).2.2
    omega
  rw [K_test size',Score] at score
  have u := (avg_range (S := layer (r-1) (T \ X)) (fun Y _ => o.range Y)).1
  change 0 ≤ K (r-1) T H X at u
  have cost := mul_le_mul_of_nonneg_right (keep_range hm hr).2.2 u
  rw [K_deficit,le_div_iff₀ v,Score,K_gain size,
    off_loss p.order.disjoint hx le_rfl h,
    off_loss p.order.disjoint hx (Nat.sub_le r 1) h,p.all,p.fresh.1,p.fresh.2,
    ← dOff,← eOff]
  linarith only [score,weight_sum m r,budget_eq b hr,
    mul_le_mul_of_nonneg_left cost v.le,congrArg (· * K r T (ind G) X) (keep_eq b hr)]

#print axioms Frame.deficit_range
#print axioms Frame.local_test
end Erdos1020.Slice.Traces
