import Erdos1020General.SignWitnessDyadSchedule
import Erdos1020General.DyadTheorem

/-! A compile certificate can be checked by reading back multiplication
schedules and linear forms. This follows the Dyad.Values proof with those
equalities as inputs, omitting the hash-based suggestion procedures. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Symbolic

variable {g : Grid} {t : Site g} {v : Erdos1020.Dyad.Inputs} {s : Point}
    {D : Bank} {c : Compiled} {l : Layout} {d : ℕ}

theorem products_sound {x : Values} {u : ℕ → ℝ} {a : Chain} {xs : Array (List ℕ)}
    (e : a.run [] List.cons = xs) (h : ∀ i, Contains t (x i) (u i)) :
    Across (Contains t) (a.evaluate g x) (xs.map fun r => (r.map u).prod) := by
  let R (y : Ball) (r : List ℕ) := Contains t y (r.map u).prod
  have one : R (Ball.literal 1) [] := by simpa [R] using Contains.literal t 1
  have step (i : ℕ) (y : Ball) (r : List ℕ) (w : R y r) :
      R (Ball.product g (x i) y) (i::r) := by
    unfold R
    rw [List.map_cons,List.prod_cons]
    exact (h i).product w
  have z := Chain.run_ok _ _ one _ _ step a
  rw [e] at z
  simpa only [Array.map_id_fun,id_eq,Chain.evaluate] using
    (z.lift (S := Contains t) (f := id) (k := fun r => (r.map u).prod)
      (fun _ _ proof => proof))

theorem forms_sound {L : Linear} {ps : Array P} {a : Chain}
    (restore : restoreLinear L = ps)
    (trace : a.run [] List.cons = L.powers.map Erdos1020.Dyad.factors)
    (h : Covers t v s) :
    Across (Contains t) (values g v L a) (ps.map (P.eval s)) := by
  have rel := products_sound trace h
  simp only [Array.map_map,Function.comp_def,by_powers] at rel
  rw [← restore,restoreLinear,Array.map_map]
  exact Across.maps _ (linear_ok rel)

theorem Compiles.encloses {p : Array Frac} (q : Compiles D p c) (h : Covers t v s) :
    Across (Contains t) (coefficients g v c) (p.map (Frac.eval s D)) := by
  have top := forms_sound q.numerators q.powers h
  have low := forms_sound q.denom q.denomPowers h
  have inv := low.lift (S := Contains t) (f := Ball.inverse g)
    (k := fun x => x⁻¹) (fun _ _ h => h.inverse)
  rw [Array.map_map] at inv
  have one : Contains t (Ball.literal 1) (((fun x : ℝ => x⁻¹) ∘ P.eval s) (P.literal 1)) := by
    simpa using Contains.literal t 1
  have vals (i : ℕ) :
      Contains t (retrieve ((values g v c.denom c.denomPowers).map (Ball.inverse g)) i)
        (recip s D i) := inv.get_map one i
  have bottom := products_sound q.divisors vals
  simp only [Array.map_map,Function.comp_def,by_divisors] at bottom
  have both := top.zip (T := Contains t) (f := Ball.product g) (k := (· * ·)) bottom
    (fun _ _ _ _ a b => a.product b)
  unfold Frac.eval
  simpa only [coefficients,Array.map_map,Array.zipWith_map,Array.zipWith_self,
    Function.comp_def,div_eq_mul_inv] using both

theorem Compiles.captures (q : Compiles D l.palette c)
    (room : g.step = 1 ∨ d+d+g.order < g.step)
    (h : Covers t v s) (ds : List ℕ) (r : Hints) :
    List.Forall₂ (Captures t (d+d+g.order))
      (Erdos1020.Dyad.assemble g d ds r l (coefficients g v c))
      (gathered s D l (Hints.atSite t d ds r)) := by
  have b : g.step = 1 ∨ d+d < g.step := by omega
  have e (i : ℕ) : Contains t ((coefficients g v c)[i]?.getD (Ball.literal 0))
      (Frac.eval s D (coefficient l.palette i)) :=
    (q.encloses h).get_map (x := Frac.nat 0) (by simpa using Contains.literal t 0) i
  exact Traces.Moments.Code.Tape.maps (Captures.col room (Bounded.weight t b ds r) e) _

#print axioms products_sound
#print axioms forms_sound
#print axioms Compiles.encloses
#print axioms Compiles.captures
end Erdos1020.Slice.SignWitness.Replay
