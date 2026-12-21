import Erdos1020General.DyadStrict

/-! Connect a negative integer score to impossibility of the corresponding moment table. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Symbolic
noncomputable section

variable {m r : ℕ} {u : Setup ((m+1)*r-1) m r} {z : Region}
    {l : Layout} {c : Compiled} {p : Spot} {a : Wire.Area} {T : Table}

def Encoded (p : Spot) (m r : ℕ) :=
  p.area = Wire.area m r ∧ ∃ t : Site p.grid,
    Covers t (p.make p.grid) (target (exactInputs m r))

theorem active_length {w : ℕ → ℝ} {D : Bank} {s : Point}
    (e : active a z = some l) : (gathered s D l w).length = width z := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp e
  simpa only [gathered,List.length_map,Array.length_toList] using (checked_layout h).1

theorem reject_score {g : Grid} {t : Site g} {v : Inputs}
    (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Admissible u z)
    (e : active (Wire.area m r) z = some l)
    (q : compile (reversed Gate.bank) l.palette = some c)
    (w : Covers t v (target (exactInputs m r))) (hints : Hints)
    (room : g.step = 1 ∨ d+d+g.order < g.step)
    (ok : (Score.final g.step (d+d+g.order) (denominator (Wire.area m r) z)
      (costs (Wire.area m r) z)
      (assemble g d (panels (Wire.area m r) z) hints l (coefficients g v c))).passes = true) :
    False := by
  have rel := Captures.all room q w (panels (Wire.area m r) z) hints
  have neg := Ceiling.final (den_pos _ _) rel (constant_one u z) (lower_variance h)
    (fun j hj => charge_bound h j (by rw [active_length e] at hj; exact hj)) ok
  have pos := positive_program hm hr rfl h _ (Hints.factored t d (shapes (m+1) z) hints)
  rw [active_ok hm hr e] at pos
  rw [panels_eq] at neg
  exact pos.not_gt neg

theorem reject {T : Table} (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Admissible u z)
    (w : Encoded p m r) (b : setup p.area z = some T)
    (f : Hints) (ok : (T.score p f).passes = true) : False := by
  obtain ⟨a,t,k⟩ := w
  rw [a] at b
  simp only [setup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at b
  obtain ⟨l,e,c,q,rfl⟩ := b
  simp only [Table.score,Spot.score] at ok
  split at ok
  · rename_i hroom
    exact reject_score hm hr h e q k f (d := p.factors) (of_decide_eq_true hroom) ok
  contradiction

theorem reject_bytes (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Admissible u z)
    (w : Encoded p m r) (b : setup p.area z = some T)
    {f : ByteArray} (ok : (T.read p f).passes = true) : False := by
  unfold Table.read at ok
  split at ok
  · exact reject hm hr h w b _ ok
  contradiction

end

#print axioms active_length
#print axioms reject_score
#print axioms reject
#print axioms reject_bytes
end Erdos1020.Dyad
