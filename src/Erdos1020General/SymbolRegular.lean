import Erdos1020General.SymbolReciprocal

/-! Remove possible extra powers of the reciprocal variables by an exact identity. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace Degree
variable {s : Point} {d : Degree} {p q : P}

theorem eval_upper (e : Balanced s) : P.eval s upper = s.B := by
  simp [upper,P.eval,Power.atPoint]
  rw [add_comm]
  exact e.symm

theorem eval_replace (e : Balanced s) (x : Power) (v : ℤ) :
    P.eval s (replace x v) = Power.atPoint s x * (v : ℝ) := by
  rw [replace,P.eval_mul,P.eval_power,eval_upper e,P.eval_atom]
  simp only [Power.atPoint,pow_zero]
  ring

theorem eval_expand (e : Balanced s) (p : P) :
    P.eval s (expand p) = P.eval s p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨x,v⟩
    change P.eval s (P.plus (replace x v) (expand l)) = _
    rw [P.eval_plus,eval_replace e,ih]
    simp only [P.eval,val_cons]

theorem eval_align (h : Wire.Safe s.toVars) (e : Balanced s.flip)
    (ok : align d p = some q) :
    P.eval s.flip q = scale s.flip d * P.eval s p := by
  unfold align at ok
  dsimp only at ok
  split at ok
  · rename_i eq; cases ok
    have a := congrArg Degree.m eq
    have b := congrArg Degree.r eq
    simp only [minus] at a b
    exact turn_eval h (by omega) (by omega)
  let v := (degree p).minus d
  have a : (degree p).m ≤ (d.add v).m := by simp only [v,minus,add]; omega
  have b : (degree p).r ≤ (d.add v).r := by simp only [v,minus,add]; omega
  have eq := P.quotient_ok ok s.flip
  rw [scale_single,eval_expand e,turn_eval h a b,scale_add] at eq
  apply mul_right_cancel₀ (flip_nz h v)
  rw [eq]
  ring

end Degree

theorem reverse_valid {s : Point} {D : Bank} (h : Wire.Safe s.toVars)
    (g : Stable D s) : Stable (reversed D) s.flip := by
  intro i
  rw [Degree.reversed_entry,Degree.ground,Degree.turn_eval h (le_refl _) (le_refl _)]
  exact mul_ne_zero (Degree.flip_nz h _) (g i)

theorem regular_eval {s : Point} {D : Bank} {a b : Frac}
    (h : Wire.Safe s.toVars) (e : Balanced s.flip) (ok : regular D a = some b) :
    Frac.eval s.flip (reversed D) b = Frac.eval s D a := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [Frac.eval,Degree.eval_align h e hp,Degree.reverse_den h]
  rw [mul_div_mul_left _ _ (Degree.flip_nz h _)]

#print axioms Degree.eval_expand
#print axioms Degree.eval_align
#print axioms reverse_valid
#print axioms regular_eval
end Erdos1020.Symbolic
