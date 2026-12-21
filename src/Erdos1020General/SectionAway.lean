import Erdos1020General.SectionLink

/-! Conditional expectation on inserting the exceptional label. The
identity below separates the missing lower mass from both true sections. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y Z : Row n} {G : Family n} {H : Row n → ℝ}

def R (r : ℕ) := ((r-1:ℕ) : ℝ) / r
def liftPart (r : ℕ) (a : Fin n) (H : Row n → ℝ) := nested (r-1-1) (part a H)
def den (n k r : ℕ) := rate n r * lowWeight (k+1) r

theorem den_pos (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    0 < den n k r :=
  mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)

theorem part_test (k : ℕ) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ)
    (hz : Z ∈ layer (r-1) (univ.erase a)) :
    part a (upperTest k r G H) Z =
      (1-lowWeight k r * R r) * H Z + lowWeight k r * R r * liftPart r a H Z +
        upWeight k r * delta a G H Z := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hz
  have off : a ∉ Z := fun h => notMem_erase _ _ (sub h)
  have he : avg (layer (r-1) Z) H = H Z := by
    rw [← sz, layer, powersetCard_self, avg,sum_singleton,card_singleton,Nat.cast_one,div_one]
  have e : (Z.card:ℝ)+1 = r := by exact_mod_cast (by omega : Z.card+1=r)
  unfold part upperTest blend nested
  rw [avg_insert Z a off _ (by omega),he,e]
  unfold delta liftPart nested part upWeight R
  ring

theorem K_part (k : ℕ) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ)
    (a : Fin n) (Y : Row n) :
    let S := univ.erase a
    K (r-1) S (part a (upperTest k r G H)) Y =
      (1-lowWeight k r * R r) * K (r-1) S H Y +
        lowWeight k r * R r * K (r-1) S (liftPart r a H) Y +
        upWeight k r * K (r-1) S (delta a G H) Y := by
  dsimp only [K]
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  refine avg_congr fun Z hz => part_test k hr _ _ ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hz
  exact mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩

theorem split_K (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (hy : Y.card = r-1) (out : a ∉ Y) (f : Row n → ℝ) :
    K r univ f Y = (1/(k:ℝ)) * K (r-1) (univ.erase a) (part a f) Y +
      (1-1/(k:ℝ)) * K r univ f (insert a Y) := by
  have hx : Y ∈ layer (r-1) (univ.erase a) :=
    mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr
      ⟨by rintro rfl; exact out hi,mem_univ _⟩,hy⟩
  have d := K_out (notMem_erase a univ) f (by omega : 1 ≤ r) hx
  have he : ((univ.erase a).card:ℝ)+1-((r-1:ℕ):ℝ) = (k:ℝ)*r := by
    refine sub_eq_iff_eq_add.mpr ?_
    have nt : (univ.erase a).card+1 = k*r + (r-1) := by
      rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,pop,Nat.succ_mul]
      have : 1 ≤ k*r := by nlinarith
      omega
    exact_mod_cast nt
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  dsimp only at d
  rw [insert_erase (mem_univ _),he,show (r:ℝ)/(k*r:ℝ) = 1/(k:ℝ) by field_simp] at d
  rw [K_erase]
  exact d

#print axioms K_part
#print axioms split_K
end Erdos1020.Slice.Ordered.Sections
