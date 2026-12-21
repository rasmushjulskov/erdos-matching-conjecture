import Erdos1020General.TraceWindow

/-! All numerical prerequisites of the seven-region split follow from
the smaller chords. The remaining analytic inputs are the three-row
step and exclusion on the covered pieces. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem piFloor_min (hi : m ≤ 14) : 3/100 < (piFloor m:ℝ) := by
  unfold piFloor
  split
  · norm_num
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  linarith only [show (m:ℝ) ≤ 14 by exact_mod_cast hi]

theorem exterior_small (hm : 3 ≤ m) (hi : m ≤ 14) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (ls : LSStatement m (r-1)) :
    (piFloor m:ℝ) < exteriorAverage (m+1) r G H ∧
      (wFloor m (r-1):ℝ) < mass m r G H (ext n (m+1)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have p := initial (by omega) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ ext n (m+1) :=
    ⟨X,hx,fun i hi => mem_filter.mpr ⟨mem_univ _,off i hi⟩⟩
  exact p.small_window o.toOnLine ls hit hm hi

theorem small_certified : SmallExterior := by
  intro m r hm hi hr ls G H o
  exact ((piFloor_min hi).trans (exterior_small hm hi hr rfl o ls).1).le

theorem exterior_floors (hm : 3 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (s : Smaller (m+1) r) :
    (piFloor m:ℝ) < exteriorAverage (m+1) r G H ∧
      (wFloor m (r-1):ℝ) < mass m r G H (ext n (m+1)) := by
  have a := s (by omega)
  rcases le_or_gt m 14 with hi | hi
  · exact exterior_small hm hi hr pop o a.2.2
  have p := initial (by omega) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ ext n (m+1) :=
    ⟨X,hx,fun i h => mem_filter.mpr ⟨mem_univ _,off i h⟩⟩
  have w := p.exterior_gap o.toOnLine hit hi a.1 a.2.1
  have ne : m ≠ 3 := by omega
  constructor
  · rw [piFloor,ite_eq_right ne]
    push_cast
    exact (exterior_large hi hr pop o a.1 a.2.1).2
  rw [wFloor,ite_eq_right ne]
  split
  · push_cast
    exact w.1
  push_cast
  exact w.2 (by omega)

theorem windows_certified : BoundsInput := windows_of_small small_certified

theorem reduction (three : ThreeExclusion) (pat : ThreePatterns.AtThree)
    (pieces : PieceInputs) : AnalyticInput :=
  by_pieces three pat windows_certified pieces

#print axioms exterior_floors
#print axioms windows_certified
#print axioms reduction
end Erdos1020.Slice.Traces
