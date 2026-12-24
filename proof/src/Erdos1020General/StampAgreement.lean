import Erdos1020General.StampColumns
import Erdos1020General.DyadScore

/-! Any order of the stored cells is allowed. Alignment identifies the real
linear functional for every choice of weights in the whole parameter area. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Erdos1020.Dyad

variable {m r i j n k b d : ℕ} {a : Wire.Area} {w : Frame} {z : Region} {s : Point}
  {p : Palette} {t : Layout}

noncomputable section

def size (a : Wire.Area) (z : Region) :=
  (table bulk (sample a).1 (sample a).2 z).length

def Aligned (a : Wire.Area) (z : Region) (t : Layout) : Prop :=
  ∀ {m r}, 2 ≤ m → 3 ≤ r → Wire.area m r = a → ∀ (v : ℕ → ℝ) (f : Key → ℝ),
    weighted v (program m r z f) = weighted (coordinate m z f)
      (gathered (Symbolic.target (exactInputs m r)) (reversed Gate.bank) t v)

theorem Span.transfer {other : Wire.Area} (scope : Reuse a other z) (h : Span a z p (addresses t) 0 n k)
    (q : p = coefficient t.palette)
    (len : n = size a z) (count : k = (Pocket.Fast.unpack (addresses t)).length) :
    Aligned other z t := by
  obtain ⟨l,g,e,rfl,rfl⟩ := h
  intro m r hm hr eq v f
  have suit := scope hm hr eq
  have b : (program m r z f).length = l.length := by
    rw [← (suit.2 bulk f).length_eq,len,size]
  have row := g hm hr suit f
  rw [List.drop_zero,List.take_of_length_le b.le] at row
  rw [row,target_eq hm hr,← by_row,← by_column]
  exact ((permutation q e count).map _).sum_eq

theorem Span.aligned (h : Span a z p (addresses t) 0 n k)
    (q : p = coefficient t.palette)
    (len : n = size a z) (count : k = (Pocket.Fast.unpack (addresses t)).length) :
    Aligned a z t := h.transfer (reuse_self a z) q len count

theorem Aligned.of_active (h : active a z = some t) : Aligned a z t := by
  intro m r hm hr e v f
  subst a
  exact active_ok hm hr h v f

theorem Aligned.nonnegative (h : Aligned (Wire.area m r) z t)
    {u : Setup ((m+1)*r-1) m r} (hm : 2 ≤ m) (hr : 3 ≤ r) (hu : Admissible u z)
    (v : ℕ → ℝ) (q : Slice.Certificate.Factored v 6 (shapes (m+1) z)) :
    0 ≤ weighted (coordinate m z u.book.get)
      (gathered (Symbolic.target (exactInputs m r)) (reversed Gate.bank) t v) := by
  rw [← h hm hr rfl]
  exact positive_program hm hr rfl hu v q

theorem Aligned.reject {g : Grid} {site : Site g} {v : Dyad.Inputs} {c : Compiled}
    {u : Setup ((m+1)*r-1) m r} (e : Aligned (Wire.area m r) z t)
    (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Admissible u z) (cols : t.cols.size = width z)
    (q : compile (reversed Gate.bank) t.palette = some c)
    (cover : Covers site v (Symbolic.target (exactInputs m r))) (hints : Hints)
    (room : g.step = 1 ∨ d+d+g.order < g.step)
    (ok : (Score.final g.step (d+d+g.order) (denominator (Wire.area m r) z)
      (costs (Wire.area m r) z)
      (Dyad.assemble g d (panels (Wire.area m r) z) hints t (Dyad.coefficients g v c))).passes = true) :
    False := by
  have rel := Captures.all room q cover (panels (Wire.area m r) z) hints
  have neg := Ceiling.final (den_pos _ _) rel (constant_one u z) (lower_variance h)
    (fun j hj => charge_bound h j (by
      simpa only [gathered,List.length_map,Array.length_toList,cols] using hj)) ok
  have pos := e.nonnegative hm hr h _ (Hints.factored site d (shapes (m+1) z) hints)
  rw [panels_eq] at neg
  exact pos.not_gt neg

end

#print axioms Span.transfer
#print axioms Span.aligned
#print axioms Aligned.of_active
#print axioms Aligned.nonnegative
#print axioms Aligned.reject
end Erdos1020.Stamp
