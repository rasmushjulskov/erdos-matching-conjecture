import Erdos1020General.MarkLast

/-! The mean and second moment below the secants used in the
three-by-three selector matrix. Use the actual fractional lower weights
in the prices, and the positive support in the selector. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m d t : ℕ} {M T : Row n} {i : Fin n} {G : Family n} {H : Row n → ℝ}

def refusalCap (m t d : ℕ) (M T : Row n) (i : Fin n) (G : Family n) (H : Row n → ℝ) :=
  Score m t
    (lineCost m 0 (failure m t ^ d) (single (t+1) M (ind G) T) (lastCost (t+1) i (ind G) T))
    (lineCost m 0 (lowerFail m t ^ d) (single t M H T) (lastCost t i H T))

theorem Frame.secants (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M i) (hd : d=1 ∨ d=2) :
    budget m t d M T G H ≤ refusalCap m t d M T i G H := by
  have h := p.hr
  have z : 2 ≤ t := by omega
  have r := ChordCut.room p.hm z (n := m*t-1) rfl
  have a := l.mean_refusal (decreasing_ind o.shifted) p.order.disjoint
    (ind_range G) (fun _ => le_rfl) p.hm p.size (by omega : m-1+(t+1-1) ≤ m*t-1) hd
  have b := l.mean_refusal o.dec p.order.disjoint o.range o.dom
    p.hm p.size (by omega : m-1+(t-1) ≤ m*t-1) hd
  rw [Nat.add_sub_cancel] at a
  rw [endpoint_lower p.hm z] at b
  exact add_le_add (mul_le_mul_of_nonneg_left a (up_nonneg p.hm z))
    (mul_le_mul_of_nonneg_left b (low_pos p.hm z).le)

theorem Frame.moment_bounds (p : Frame m (t+1) M T) (G : Family n) (H : Row n → ℝ) :
    0 ≤ budget m t 1 M T G H ∧ budget m t 1 M T G H ^ 2 ≤ budget m t 2 M T G H := by
  have hr := p.hr
  have ht : 2 ≤ t := by omega
  have s := p.room
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  obtain ⟨x,y⟩ := pull_budget im m t M G H
  have l := (low_pos p.hm ht).le
  have u := up_nonneg p.hm ht
  constructor
  · rw [budget,Score]
    simp only [pow_one]
    exact add_nonneg (mul_nonneg u (div_nonneg (sum_nonneg fun _ _ => refusal_nn _ _ _ _ _)
      (Nat.cast_nonneg _))) (mul_nonneg l
      (div_nonneg (sum_nonneg fun _ _ => refusal_nn _ _ _ _ _) (Nat.cast_nonneg _)))
  rw [← x,← y,← sub_nonneg]
  exact TwoLayer.var_nn (by omega) l (by unfold upWeight at u; linarith) _ _

theorem Frame.last_bounds (p : Frame m (t+1) M T) (l : Last M i)
    {f : Row n → ℝ} (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (dec : Decreasing f) (s : ℕ) :
    xParam m*lastCost s i f T ≤ single s M f T ∧ single s M f T ≤ lastCost s i f T := by
  have h := p.hm
  rw [single_mean,lastCost,← avg_mul_left]
  refine ⟨avg_mono fun X hx => ?_,avg_mono fun X hx => l.worst_le dec
    (p.order.disjoint.mono_right (mem_powersetCard.mp hx).1)⟩
  have g := l.amount rf X
  rw [p.size] at g
  rw [xParam,one_div,inv_mul_le_iff₀ (by positivity)]
  exact g

#print axioms Frame.secants
#print axioms Frame.moment_bounds
#print axioms Frame.last_bounds
end Erdos1020.Slice.Traces
