import Erdos1020General.StampBands

/-! When two areas have the same ordering and fees, and all scalars
used in the program agree, the entire literal layout can be reused. -/

namespace Erdos1020.Stamp.Common
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Batch Source)
variable {a b : Wire.Area} {z : Region} {s : Wire.Vars} {i j d n : ℕ}

noncomputable section

def ColumnsEq (a b : Wire.Area) (z : Region) :=
  (((sample a).1+1 ≤ 4) = ((sample b).1+1 ≤ 4)) ∧
  products ((sample a).1+1) z = products ((sample b).1+1) z ∧
  fees ((sample a).1+1) (sample a).2 z = fees ((sample b).1+1) (sample b).2 z

theorem ColumnsEq.coord (h : ColumnsEq a b z) (f : Key → ℝ) :
    coordinate (sample a).1 z f = coordinate (sample b).1 z f := by
  funext k
  simp only [coordinate,← at_decode,wordAt,h.2.1]

theorem ColumnsEq.supplement (h : ColumnsEq a b z) (f : Key → ℝ) :
    bounds (sample a).1 (sample a).2 z f = bounds (sample b).1 (sample b).2 z f := by
  simp only [bounds,h.1,h.2.2,h.coord f]

def Twin (a b : Wire.Area) (z : Region) :=
  ColumnsEq a b z ∧ ∀ s f, virtual a z s f = virtual b z s f

theorem Twin.shift {p : Palette} {l : Batch} (h : Twin a b z) (r : RowsAt a z p i n l) :
    RowsAt b z p i n l := by
  refine ⟨?_,r.2⟩
  intro m r' hm hr f
  rw [← h.2 _ f,r.1 hm hr f,rates,rates,h.1.coord f]

theorem Twin.copy {p : Palette} {l : Batch} {S : Source}
    (h : Twin a b z) (r : Interval a z p S i n d l) : Interval b z p S i n d l :=
  ⟨h.shift r.1,r.2⟩

theorem Twin.size_eq (h : Twin a b z) : size a z = size b z := by
  let f : Key → ℝ := fun _ => 0
  rw [size,size,(virtual_ok (m := 2) (r := 3) le_rfl le_rfl a bulk z f).length_eq,
    (virtual_ok (m := 2) (r := 3) le_rfl le_rfl b bulk z f).length_eq,h.2]

theorem Twin.layout {c : Print.Columns} {p : Palette} {l : Batch} {k : ℕ}
    (h : Twin a b z)
    (r : Interval a z (Print.palette k p) (Print.source c) 0 n d l)
    (len : n = size a z) (num : d = (Pocket.Fast.unpack (Print.source c)).length) :
    Aligned b z (Print.layout k p c) :=
  (h.copy r).finish (len.trans h.size_eq) num

theorem Supported.all {c : Mask} {l : List (Term Entry)} (h : Supported l c 0 n)
    (len : l.length = n) : c.covers l = true := by
  simpa only [List.drop_zero,List.take_of_length_le len.le] using h.2

theorem bulk_twin (col : ColumnsEq a b z) (hz : marked z = false)
    (all : centralVars.agree a z b z) : Twin a b z := by
  refine ⟨col,?_⟩
  intro s f
  have e : edges.agree a z b z := by
    intro k h
    apply all
    cases k <;> first | rfl | contradiction
  have p := Mask.rows e s f (frontAll.all prefix_len)
  have q := Mask.rows all s f (baseAll.all base_len)
  simp only [unfold_rows,front,markedRows,tailRows,hz,Bool.false_eq_true,↓reduceIte,
    p,q,col.supplement f]

theorem grid_x (z : Region) : Twin .grid .x z := by
  have col : ColumnsEq .grid .x z := by cases z <;> exact ⟨propext (by decide),rfl,rfl⟩
  refine ⟨col,?_⟩
  intro s f
  have e : numeric s .grid z = numeric s .x z := by
    funext k
    rw [← formula_eq,← formula_eq]
    cases k with
    | name key => cases key <;> cases z <;> rfl
    | rank => rfl
    | prob => rfl
  have g : Code.run s .grid z f = Code.run s .x z f := by
    funext t
    rw [← Tape.unroll_eq,← Tape.unroll_eq,e]
  simp only [virtual,g,col.supplement f]

theorem grid_y (z : Region) (hz : marked z = false) : Twin .grid .y z := by
  apply bulk_twin _ hz
  · intro k h
    cases k <;> cases z <;> first | rfl | contradiction
  cases z <;> exact ⟨propext (by decide),rfl,rfl⟩

theorem far_corner : Twin .grid .corner .far := by
  apply bulk_twin _ rfl
  · intro k h
    cases k <;> first | rfl | contradiction
  exact ⟨propext (by decide),rfl,rfl⟩

end
#print axioms Twin.layout
#print axioms grid_x
#print axioms grid_y
#print axioms far_corner
end Erdos1020.Stamp.Common
