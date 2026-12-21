import Erdos1020General.SectionLocal

/-! Average the through section. Shortening a disjoint sample transfers
the value test to the lifted lower link without a correlation error. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

abbrev ground (a : Fin n) : Row n := univ.erase a
def Final (a : Fin n) := ∀ i, i ≠ a → i < a
theorem Final.last (ha : Final a) (Y : Row n) : ∀ i ∉ insert a Y, i < a :=
  fun i hi => ha i (fun h => hi (h.symm ▸ mem_insert_self _ _))

theorem lifted (ha : Final a) (hr : 2 ≤ r) (p : Pair k r G H)
    (hy : Y ∈ layer (r-1) (ground a)) :
    0 ≤ liftPart r a H Y ∧ liftPart r a H Y ≤ H Y := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have off : a ∉ Y := fun h => notMem_erase _ _ (sub h)
  have ne : (layer (r-1-1) Y).Nonempty := powersetCard_nonempty.mpr (by omega)
  refine ⟨div_nonneg (sum_nonneg fun X _ => (p.range _).1) (Nat.cast_nonneg _),?_⟩
  rw [← avg_const ne (H Y)]
  refine avg_mono fun Z hz => ?_
  obtain ⟨zy,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨i,hi,iz,e⟩ := Traces.one_more zy (by omega)
  have ia : i ≠ a := by rintro rfl; exact off hi
  rw [← e]
  exact p.dec.compare (ha _ ia) iz (fun h => off (zy h))

theorem short_value (room : 2*r ≤ n) (k : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    dot (layer (r-1) (ground a)) (liftPart r a H) (part a (value k r G H)) =
    dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) := by
  have cap : r-1+r ≤ (ground a).card := by
    rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have c := shorten_left cap (Nat.sub_le (r-1) 1) (part a H) (upperTest k r G H)
  have h := avg_inc_marginal (by omega : r-1 ≤ (ground a).card) (Nat.sub_le _ 1) (part a H)
  have id : part a (value k r G H) =
      fun Y => upWeight k r - K r (ground a) (upperTest k r G H) Y := by
    ext Y
    rw [part,value,K_erase]
  rw [id]
  unfold dot liftPart
  simp_rw [mul_sub,avg_sub,avg_mul_right]
  exact congrArg₂ (· - ·) (congrArg (· * upWeight k r) h) c

theorem transfer (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) ≤
      dot (layer (r-1) (ground a)) H (part a (value k r G H)) := by
  rw [← short_value (off_size hk hr pop).2.2]
  refine avg_mono fun Y hy => ?_
  obtain ⟨lo,le⟩ := lifted ha hr p hy
  by_cases h : 0 < H Y
  · have off : a ∉ Y := fun hh => notMem_erase _ _ ((mem_powersetCard.mp hy).1 hh)
    exact mul_le_mul_of_nonneg_right le
      (sub_nonneg.mpr (p.off_upper hk hr pop ls (p.insert h off)).1)
  have z := le_antisymm (le_of_not_gt h) (p.range Y).1
  rw [le_antisymm (le.trans z.le) lo,z]

#print axioms lifted
#print axioms short_value
#print axioms transfer
end Erdos1020.Slice.Ordered.Sections
