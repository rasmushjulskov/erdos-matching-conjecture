import Erdos1020General.PencilRect

/-! Run the two endpoint tests and the seven cubic signs separately to bound memory use. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

def part {α : Type} (p : List α) (idx : ℕ) :=
  if idx = 0 then p.take 12 else if idx = 1 then (p.drop 12).take 12 else p.drop 24

theorem total_check {α : Type} {p : List α} {f : α → Bool} (a : (part p 0).all f = true)
    (b : (part p 1).all f = true) (c : (part p 2).all f = true) : p.all f = true := by
  have t : part p 0 ++ (part p 1 ++ part p 2) = p := by
    change p.take 12 ++ ((p.drop 12).take 12 ++ p.drop (12+12)) = p
    rw [← List.drop_drop,List.take_append_drop,List.take_append_drop]
  rw [← t,List.all_append,List.all_append,a,b,c]
  rfl

def tile (i j k l idx : ℕ) :=
  let _ : Arithmetic (Strip 2) := Jet.ops Ball.span 2
  let _ : Arithmetic (Rect 2 2) := Jet.ops (outerUnit 2) 2
  let p := program (rectData 1 1 i j k l)
  (part p idx).all fun a => (collapse 2 2 a).pos

theorem join_tile {i j k l : ℕ} (a : tile i j k l 0 = true)
    (b : tile i j k l 1 = true) (c : tile i j k l 2 = true) :
    runRect 1 1 i j k l = true := by
  let _ : Arithmetic (Strip 2) := Jet.ops Ball.span 2
  let _ : Arithmetic (Rect 2 2) := Jet.ops (outerUnit 2) 2
  exact total_check (p := program (rectData 1 1 i j k l))
    (f := fun a => (collapse 2 2 a).pos) a b c

def inside (x : ℝ) (i j : ℕ) : Prop := |j*x-i| ≤ 1

theorem adjustment (x : ℝ) {j : ℕ} (hj : 0 < j) (i : ℕ) :
    x = (i:ℝ)/j+(j*x-i)*(1/j) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast hj
  field_simp
  ring

theorem on_tile {m r i j k l : ℕ} (hm : 24 ≤ m) (hr : 24 ≤ r)
    (ok : runRect 1 1 i j k l = true) (hj : 0 < j) (hl : 0 < l)
    (p : inside (reciprocal m) i j) (q : inside (reciprocal r) k l) :
    Signs (exactInputs m r) :=
  rect_valid hm hr p q (adjustment _ hj _) (adjustment _ hl _) ok

#print axioms total_check
#print axioms join_tile
#print axioms on_tile
end Erdos1020.Slice.Traces.Pencil.Calc
