import Erdos1020General.SymbolTurn
import Erdos1020General.SymbolAreas

/-! A shared nonzero scale for the numerator and all denominator factors. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def Point.flip (s : Point) : Point :=
  ⟨{s.toVars with m := s.m⁻¹, r := s.r⁻¹},s.g⟩

def Balanced (s : Point) := s.B = s.b + s.m*s.g

namespace Degree
variable {s : Point} {d : Degree} {p : P}
noncomputable def scale (s : Point) (d : Degree) := s.m^d.m * s.r^d.r

theorem flip_nz (h : Wire.Safe s.toVars) (d : Degree) : scale s.flip d ≠ 0 := by
  have hm : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have hr : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  simp only [scale,Point.flip]
  positivity

theorem scale_add (s : Point) (a b : Degree) :
    scale s (a.add b) = scale s a * scale s b := by
  simp only [scale,add,pow_add]
  ring

theorem scale_single (s : Point) (a : Degree) :
    P.eval s [(a.ex,1)] = scale s a := by
  simp [scale,ex,Power.atPoint]

theorem reverse_pow {x : ℝ} (hx : 0 < x) (h : i ≤ j) :
    (x⁻¹)^(j-i) = (x⁻¹)^j * x^i := by
  conv_rhs => lhs; rhs; rw [← Nat.sub_add_cancel h]
  rw [pow_add,mul_assoc,inv_pow x i,inv_mul_cancel₀ (pow_ne_zero i hx.ne'),mul_one]

theorem swap_eval (h : Wire.Safe s.toVars) (a : Power)
    (u : a.m ≤ d.m) (v : a.r ≤ d.r) :
    Power.atPoint s.flip (swap d a) = scale s.flip d * Power.atPoint s a := by
  have hm : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have hr : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  simp only [scale,Power.atPoint,Point.flip,swap,reverse_pow hm u,reverse_pow hr v]
  ring

theorem turn_eval (h : Wire.Safe s.toVars)
    (u : (degree p).m ≤ d.m) (v : (degree p).r ≤ d.r) :
    P.eval s.flip (turn d p) = scale s.flip d * P.eval s p := by
  induction p with
  | nil => simp [turn]
  | cons x l ih =>
    rcases x with ⟨x,c⟩
    simp only [degree,max_le_iff] at u v
    change P.eval s.flip ((swap d x,c)::turn d l) = _
    simp only [P.eval,val_cons,swap_eval h x u.2 v.2] at ih ⊢
    rw [ih u.1 v.1,mul_add,mul_assoc]

theorem reversed_entry (D : Bank) (i : ℕ) :
    entry (reversed D) i = ground (entry D i) := by
  simp only [reversed,entry,Array.getElem?_map]
  cases D[i]? <;> rfl

theorem reverse_den (h : Wire.Safe s.toVars) (D : Bank) (l : List ℕ) :
    den s.flip (reversed D) l = scale s.flip (total D l) * den s D l := by
  induction l with
  | nil => simp [scale,total]
  | cons i l ih =>
    rw [den_cons,den_cons,reversed_entry,ground,turn_eval h (le_refl _) (le_refl _),
      ih,total,scale_add]
    ring

end Degree

#print axioms Degree.flip_nz
#print axioms Degree.swap_eval
#print axioms Degree.turn_eval
#print axioms Degree.reverse_den
end Erdos1020.Symbolic
