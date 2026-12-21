import Erdos1020General.AnchorSlice

/-! The two count indicators on a disjoint upper row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r d : ℕ} {M T X : Row n}

theorem Frame.exterior_count (p : Frame m r M T) (X : Row n) :
    countMark M X + countMark T X = X.card := by
  have e : Disjoint (M ∩ X) (T ∩ X) :=
    p.order.disjoint.mono inter_subset_left inter_subset_left
  rw [countMark,countMark,← card_union_of_disjoint e,← union_inter_distrib_right,p.all,univ_inter]

theorem Frame.escaped (p : Frame m r M T) (hx : X ∈ space r (Fin n)) :
    (M \ X).card = M.card-countMark M X ∧
    (T \ X).card = T.card-(r-countMark M X) := by
  have t := p.exterior_count X
  rw [(mem_powersetCard.mp hx).2] at t
  rw [show r-countMark M X = countMark T X by omega,countMark,countMark,
    card_sdiff,card_sdiff,inter_comm X M,inter_comm X T]
  exact ⟨rfl,rfl⟩

theorem Frame.away_mask (p : Frame m r M T) (hx : X ∈ space r (Fin n)) (hd : d ≤ 1)
    (cnt : countMark M X ≤ 1) :
    K r univ (mask M d) X =
      chance r (M.card-countMark M X) (T.card-(r-countMark M X)) d := by
  have off : Disjoint (M \ X) (T \ X) :=
    p.order.disjoint.mono sdiff_subset sdiff_subset
  have a : (M \ X) ∪ (T \ X) = univ \ X := by rw [← union_sdiff_distrib,p.all]
  have h := p.room
  have r0 := p.hr
  have m0 := p.hm
  have b : d ≤ min r (M \ X).card := by rw [(p.escaped hx).1,p.size]; omega
  have c : r ≤ (T \ X).card := by rw [(p.escaped hx).2]; omega
  rw [K,← (p.escaped hx).1,← (p.escaped hx).2,← mask_mass off b c,a]
  refine avg_congr fun Y hy => ?_
  have e : (M \ X) ∩ Y = M ∩ Y := by
    ext i
    have q : i ∈ Y → i ∉ X := fun u => (mem_sdiff.mp ((mem_powersetCard.mp hy).1 u)).2
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [mask,mask,countMark,countMark,e]

theorem Frame.away_zero (p : Frame m r M T) (hx : X ∈ space r (Fin n))
    (cnt : countMark M X = 0) :
    K r univ (mask M 0) X = failure m r-xParam m*lowerFail m r := by
  have v := p.hr
  rw [p.away_mask hx (by decide) (by omega),cnt,tsub_zero,tsub_zero,chance_zero,p.fresh.1,
    fail_eq p.hm (by omega)]
  ring

theorem Frame.away_one (p : Frame m r M T) (hx : X ∈ space r (Fin n))
    (cnt : countMark M X = 1) :
    K r univ (mask M 0) X = failure m r ∧ K r univ (mask M 1) X = lowerFail m r := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have e : T.card-(r-1) = T.card-r+1 := by omega
  have z : M.card-1+(T.card-r+1) = m*r-1 := by
    have := p.after.2
    have := p.size
    omega
  have a : avoid r (M.card-1) (T.card-r+1) = failure m r := by
    rw [avoid,z,p.before.1]
  rw [p.away_mask hx (by decide : 0 ≤ 1) (by omega),p.away_mask hx le_rfl (by omega),cnt,e,
    chance_zero,singleton_ratio (by omega) (by omega),a,fail_eq p.hm (by omega)]
  refine ⟨rfl,?_⟩
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [Nat.cast_add,Nat.cast_one,p.after_real,p.size,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_one,show (m:ℝ)*(r-1)-r+1=((m:ℝ)-1)*(r-1) by ring]
  field_simp

#print axioms Frame.away_mask
#print axioms Frame.away_zero
#print axioms Frame.away_one
end Erdos1020.Slice.Traces
