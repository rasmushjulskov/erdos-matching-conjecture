import Erdos1020General.DyadRoster

/-! The executable enumeration covers every allowed integer pair in the correct parameter range. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Erdos1020.Domains Slice.Traces.Moments

variable {m r : ℕ} {p : Spot} {z : Region}

def Span.holds (p : Span) (n : ℕ) := p.a*n ≤ p.b ∧ p.d ≤ p.c*n

def Applies (p : Spot) (m r : ℕ) :=
  match p with
  | .fixed i j => m = i ∧ r = j
  | .horizontal j a => 24 ≤ m ∧ r = j ∧ a.holds m
  | .vertical i a => 24 ≤ r ∧ m = i ∧ a.holds r
  | .corner a b => 24 ≤ m ∧ 24 ≤ r ∧ a.holds m ∧ b.holds r

theorem Applies.area (h : Applies p m r) : p.area = Wire.area m r := by
  cases p with
  | fixed i j => obtain ⟨rfl,rfl⟩ := h; rfl
  | horizontal j a =>
    obtain ⟨v,rfl,_⟩ := h
    simp [Spot.area,Wire.area,v,show ¬m ≤ 3 by omega]
  | vertical i a =>
    obtain ⟨v,rfl,_⟩ := h
    simp [Spot.area,Wire.area,v]
  | corner a b =>
    obtain ⟨v,u,_⟩ := h
    exact (Wire.area_corner.mpr ⟨by omega,u⟩).symm

theorem apply_horizontal {s : Segment} (h : s.holds m) (hm : 24 ≤ m) :
    Applies (horizontal r s) m r := by
  unfold horizontal
  split
  · rename_i e
    simp only [Segment.holds,Fraction.below,Fraction.above,e.1,e.2.1,one_mul] at h
    exact ⟨by omega,rfl⟩
  exact ⟨hm,rfl,h⟩

theorem apply_vertical {s : Segment} (h : s.holds r) (hr : 24 ≤ r) :
    Applies (vertical m s) m r := by
  unfold vertical
  split
  · rename_i e
    simp only [Segment.holds,Fraction.below,Fraction.above,e.1,e.2.1,one_mul] at h
    exact ⟨rfl,by omega⟩
  exact ⟨hr,rfl,h⟩

theorem pick_line {l : List (List Segment)} {start count i n : ℕ}
    (ok : Domains.strips 24 count l = true)
    (lo : start ≤ i) (hi : i < start+count) (hn : 24 ≤ n) (f : ℕ → Segment → Spot) :
    ∃ t : Segment, t.holds n ∧ f i t ∈ Dyad.strips f start l := by
  apply all_strips ok (P := fun i n => ∃ t : Segment,
    t.holds n ∧ f i t ∈ Dyad.strips f start l) _ lo hi hn
  intro j row e t mem u hit
  have v : (row,j) ∈ l.zipIdx := List.mem_of_getElem? (i := j) (by simp [e])
  exact ⟨t,hit,List.mem_flatMap.mpr ⟨_,v,List.mem_map_of_mem mem⟩⟩

theorem pick_rectangle (mesh : Mesh) (box : Box) (h : box.holds m r)
    (hm : 24 ≤ m) (hr : 24 ≤ r) : ∃ p ∈ rectangles mesh box, Applies p m r := by
  induction mesh generalizing box with
  | leaf =>
    exact ⟨_,List.mem_singleton_self _,hm,hr,⟨h.1,h.2.1⟩,h.2.2⟩
  | x a l b il ib =>
    rw [rectangles]
    rcases Nat.le_total a.den (a.num*m) with v|v
    · obtain ⟨p,e,u⟩ := il {box with x1 := a} ⟨h.1,v,h.2.2⟩
      exact ⟨p,List.mem_append_left _ e,u⟩
    obtain ⟨p,e,u⟩ := ib {box with x0 := a} ⟨v,h.2⟩
    exact ⟨p,List.mem_append_right _ e,u⟩
  | y a l b il ib =>
    rw [rectangles]
    rcases Nat.le_total a.den (a.num*r) with v|v
    · obtain ⟨p,e,u⟩ := il {box with y1 := a} ⟨h.1,h.2.1,h.2.2.1,v⟩
      exact ⟨p,List.mem_append_left _ e,u⟩
    obtain ⟨p,e,u⟩ := ib {box with y0 := a} ⟨h.1,h.2.1,v,h.2.2.2⟩
    exact ⟨p,List.mem_append_right _ e,u⟩

theorem cover (z : Region) (hm : 2 ≤ m) (hr : 3 ≤ r) :
    ∃ p ∈ roster z, Applies p m r := by
  have ok := plan_valid z
  simp only [Plan.valid,Bool.and_eq_true] at ok
  simp only [roster,List.mem_append]
  rcases Nat.lt_or_ge m 24 with a|a
  · rcases Nat.lt_or_ge r 24 with b|b
    · have h : m ∈ List.range' 2 22 :=
        List.mem_range'.mpr ⟨m-2,by omega,by omega⟩
      have u : r ∈ List.range' 3 21 :=
        List.mem_range'.mpr ⟨r-3,by omega,by omega⟩
      have mem : Spot.fixed m r ∈ pairs :=
        List.mem_flatMap.mpr ⟨_,h,List.mem_map_of_mem u⟩
      exact ⟨_,.inl (.inl (.inl (.inl (.inl mem)))),rfl,rfl⟩
    by_cases two : m = 2
    · subst m
      obtain ⟨s,t,v⟩ := reaches (tri_valid z) b
      exact ⟨_,.inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem t))))),
        apply_vertical v b⟩
    by_cases three : m = 3
    · subst m
      obtain ⟨s,t,v⟩ := reaches ok.1.1.1 b
      exact ⟨_,.inl (.inl (.inl (.inr (List.mem_map_of_mem t)))),apply_vertical v b⟩
    obtain ⟨s,v,e⟩ := pick_line ok.1.2 (show 4 ≤ m by omega) (by omega) b vertical
    exact ⟨_,.inl (.inr e),apply_vertical v b⟩
  rcases Nat.lt_or_ge r 24 with b|b
  · obtain ⟨s,v,e⟩ := pick_line ok.1.1.2 hr (by omega) a horizontal
    exact ⟨_,.inl (.inl (.inr e)),apply_horizontal v a⟩
  have h : corner.holds m r := in_corner (k := m+1) (by omega) b
  obtain ⟨p,e,u⟩ := pick_rectangle (plan z).mesh corner h a b
  exact ⟨p,.inr e,u⟩

#print axioms Applies.area
#print axioms apply_horizontal
#print axioms apply_vertical
#print axioms pick_line
#print axioms pick_rectangle
#print axioms cover
end Erdos1020.Dyad
