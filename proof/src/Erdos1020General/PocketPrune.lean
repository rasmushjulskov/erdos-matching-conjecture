import Erdos1020General.PocketProof

/-! Remove five signed points and nine unnecessary rectangles on the integer lattice. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}
set_option Elab.async false

open Dyad

/-- On a cut in the second coordinate, give the common boundary to the
child with the larger reciprocal. The top boundary 1/24 stays included. -/
def live (p : Span) :=
  decide (p.d ≤ p.c*24 ∨ p.c = 0 ∨ p.a*(p.d/p.c+1) ≤ p.b)

def isFar : Region → Bool
  | .far => true
  | _ => false

theorem isFar_iff : isFar z = true ↔ z = .far := by cases z <;> simp [isFar]

def keep (z : Region) : Spot → Bool
  | .corner _ y => live y
  | .fixed j t => !decide (isFar z = true ∧ j ≤ 6 ∧ t = 3)
  | _ => true

theorem live_of {s : Span} (p : s.holds r)
    (h : s.d ≤ s.c*24 ∨ s.d < s.c*r) : live s = true := by
  rw [live,decide_eq_true_eq]
  rcases h with h|h
  · exact .inl h
  by_cases z : s.c = 0
  · exact .inr (.inl z)
  have e : s.d / s.c < r := (Nat.div_lt_iff_lt_mul (by omega : 0 < s.c)).mpr
    (by rw [Nat.mul_comm]; exact h)
  exact .inr (.inr (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt e)) p.1))

theorem visit (tree : Mesh) (box : Box) (h : box.holds m r)
    (hm : 24 ≤ m) (hr : 24 ≤ r)
    (openEnd : box.y1.den ≤ box.y1.num*24 ∨ box.y1.den < box.y1.num*r) :
    ∃ p ∈ rectangles tree box, Applies p m r ∧ keep z p = true := by
  induction tree generalizing box with
  | leaf =>
    refine ⟨_,List.mem_singleton_self _,⟨hm,hr,⟨h.1,h.2.1⟩,h.2.2⟩,?_⟩
    exact live_of (s := spanOf box.y0 box.y1) (r := r) h.2.2 openEnd
  | x a l b il ib =>
    rw [rectangles]
    rcases Nat.le_total a.den (a.num*m) with v|v
    · obtain ⟨p,e,u⟩ := il {box with x1 := a} ⟨h.1,v,h.2.2⟩ openEnd
      exact ⟨p,List.mem_append_left _ e,u⟩
    obtain ⟨p,e,u⟩ := ib {box with x0 := a} ⟨v,h.2⟩ openEnd
    exact ⟨p,List.mem_append_right _ e,u⟩
  | y a l b il ib =>
    rw [rectangles]
    rcases Nat.lt_or_ge a.den (a.num*r) with v|v
    · obtain ⟨p,e,u⟩ := il {box with y1 := a} ⟨h.1,h.2.1,h.2.2.1,v.le⟩ (.inr v)
      exact ⟨p,List.mem_append_left _ e,u⟩
    obtain ⟨p,e,u⟩ := ib {box with y0 := a} ⟨h.1,h.2.1,v,h.2.2.2⟩ openEnd
    exact ⟨p,List.mem_append_right _ e,u⟩

def needed (z : Region) := (roster z).filter (keep z)

theorem covered (hm : 2 ≤ m) (hr : 3 ≤ r) (skip : ¬ (z = .far ∧ m ≤ 6 ∧ r = 3)) :
    ∃ p ∈ needed z, Applies p m r := by
  by_cases e : 24 ≤ m ∧ 24 ≤ r
  · obtain ⟨p,h,w,t⟩ := visit (z := z) (m := m) (r := r)
      (plan z).mesh corner (in_corner (k := m+1) (by omega) e.2) e.1 e.2 (.inl le_rfl)
    exact ⟨p,List.mem_filter.mpr ⟨List.mem_append_right _ h,t⟩,w⟩
  obtain ⟨p,h,w⟩ := cover z hm hr
  refine ⟨p,List.mem_filter.mpr ⟨h,?_⟩,w⟩
  cases p with
  | fixed a b => obtain ⟨rfl,rfl⟩ := w; simp [keep,isFar_iff,skip]
  | corner a b => exact False.elim (e ⟨w.1,w.2.1⟩)
  | _ => rfl

theorem small_far (hm : 2 ≤ m) (pick : z = .far ∧ m ≤ 6 ∧ r = 3)
    {u : Setup ((m+1)*r-1) m r} : ¬ Admissible u z := by
  obtain ⟨rfl,s,rfl⟩ := pick
  interval_cases m
  · exact At33.excluded
  · exact At43.excluded
  · exact At53.excluded
  · exact At63.excluded
  · exact At73.excluded

set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

theorem low_count : (needed .low).length = 1231 := by decide +kernel
theorem middle_count : (needed .middle).length = 994 := by decide +kernel
theorem far_count : (needed .far).length = 975 := by decide +kernel
theorem small_count : (needed .small).length = 749 := by decide +kernel
theorem medium_count : (needed .medium).length = 1197 := by decide +kernel
theorem large_count : (needed .large).length = 901 := by decide +kernel

theorem count : (zones.flatMap needed).length = 6047 := by
  simp only [zones,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    low_count,middle_count,far_count,small_count,medium_count,large_count]

#print axioms live_of
#print axioms visit
#print axioms covered
#print axioms small_far
#print axioms count
end Erdos1020.Pocket
