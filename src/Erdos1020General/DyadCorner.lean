import Erdos1020General.DyadTaylor

/-! On the simultaneous tail, both pairs of weights and the divided difference are enclosed. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

theorem ok_pair {e : Errors} (h : Contains t a x) (f : Contains t b y)
    (u : e.within (tailL 36) (tailH 36) (tailG 24)) :
    Represents t (pair g a b) (Parameters.corner false x y 36 24 e) := by
  rw [pair, Parameters.corner]
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨hl,hh⟩ := ok_logs h f 36
  have d := ok_exp (extend hl u.1 log_cost)
  have w := extend hh u.2.1 quotient_cost
  have v := (square h).product w
  have q := ok_relative v u.2.2
  have D := d.product ((ok_one t).add (v.product q))
  exact ok_pack h f d D ((d.product w).product q)

theorem ok_corner (hm : 24 ≤ m) (hr : 24 ≤ r)
    (h : Contains t a (reciprocal m)) (f : Contains t b (reciprocal r)) :
    Covers t (corner g a b) (Symbolic.target (exactInputs m r)) := by
  obtain ⟨e,j,u,v,w⟩ := rectangle_integer hm hr
  rw [← w]
  exact ok_join h f (ok_pair h f u) (ok_pair h (ok_prev f) v)

end Make

#print axioms Make.ok_pair
#print axioms Make.ok_corner
end Erdos1020.Dyad
