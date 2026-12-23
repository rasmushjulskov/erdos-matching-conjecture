import Erdos1020General.NodeDifferences

/-! Move arguments and subtract adjacent divided differences at any position in the list. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem front (n : ℕ) {x : ℝ} (xs ys : List ℝ)
    (hx : p.Safe x) (h : p.Good (xs++ys)) :
    p.dd n (xs++x::ys) = p.dd n (x::(xs++ys)) := by
  apply Eq.symm
  exact p.perm n List.perm_middle.symm (p.cons.mpr ⟨hx,h⟩)

theorem exchange (n : ℕ) (xs ys : List ℝ) (hx : p.Safe x) (hy : p.Safe y)
    (h : p.Good (xs++ys)) :
    p.dd n (xs++x::y::ys) = p.dd n (xs++y::x::ys) := by
  have t := List.Perm.append_left xs (List.Perm.swap y x ys)
  apply p.perm n t
  intro u m
  rcases List.mem_append.mp m with l|r
  · exact h _ (List.mem_append.mpr (Or.inl l))
  rcases List.mem_cons.mp r with rfl|e
  · exact hx
  rcases List.mem_cons.mp e with rfl|e
  · exact hy
  exact h _ (List.mem_append.mpr (Or.inr e))

theorem difference (n : ℕ) (xs ys : List ℝ) (hx : p.Safe x) (hy : p.Safe y)
    (h : p.Good (xs++ys)) :
    (y-x)*p.dd n (xs++x::y::ys) = p.dd n (xs++x::ys)-p.dd n (xs++y::ys) := by
  have g : p.Good (xs++y::ys) := by
    intro w hw
    rcases List.mem_append.mp hw with a|b
    · exact h _ (List.mem_append.mpr (Or.inl a))
    rcases List.mem_cons.mp b with rfl|d
    · exact hy
    exact h _ (List.mem_append.mpr (Or.inr d))
  have e := p.perm n (List.Perm.cons x
    (List.perm_middle : (xs++y::ys).Perm (y::(xs++ys)))) (p.cons.mpr ⟨hx,g⟩)
  rw [p.front n xs (y::ys) hx g,e,p.diff_dd n hx hy,
    ← p.front n xs ys hx h,← p.front n xs ys hy h]

end Data

#print axioms Data.difference
#print axioms Data.exchange
end Erdos1020.Slice.Traces.Peak.Nodes
