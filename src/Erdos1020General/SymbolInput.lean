import Erdos1020General.SymbolRegular

/-! Identify the reciprocal coordinates with the exact seven scalar inputs. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def target (x : Inputs) : Point :=
  ⟨⟨x.x,x.y,x.b,x.B,x.bt,x.Bt⟩,x.change/(1-x.x*x.y)⟩

theorem actual_ok (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Wire.Safe (actual m r).toVars := Wire.safe hm hr

theorem balance (hm : 2 ≤ m) (r : ℕ) : Balanced (actual m r).flip := by
  have n : (m : ℝ) ≠ 0 := by positivity
  simp only [Balanced,actual,Point.flip,Wire.source]
  field_simp
  ring

theorem gap_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (exactInputs m r).change / (1 - reciprocal m * reciprocal r) =
    ((Wire.source m r).B - (Wire.source m r).b) * (m : ℝ) := by
  have diff : (exactInputs m r).change =
      ((Wire.source m r).B - (Wire.source m r).b) * ((m : ℝ) - reciprocal r) := by
    conv_lhs => rw [← fixed_eq hm hr]
    simp only [fixed,Wire.source,point_eq hm (by omega : 2 ≤ r),point_eq (k := m+1) (by omega)
      (by omega : 2 ≤ r)]
  have g : 0 < 1 - reciprocal m * reciprocal r := by
    have e := rec_lt hm
    have v := rec_lt (show 2 ≤ r by omega)
    have a := rec_pos (show 1 ≤ m by omega)
    nlinarith
  rw [diff,div_eq_iff g.ne']
  have n : (m : ℝ) ≠ 0 := by positivity
  rw [show reciprocal m = 1/(m:ℝ) from rfl]
  field_simp

theorem target_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    target (exactInputs m r) = (actual m r).flip := by
  unfold target
  change Point.mk _ ((exactInputs m r).change / (1-reciprocal m*reciprocal r)) = _
  rw [gap_eq hm hr]
  simp [actual,exactInputs,Point.flip,reciprocal,Wire.source]

def convertTerm (x : ℕ × Frac) :=
  (regular Gate.bank x.2).map (fun u => (x.1,u))

def converted (a : Wire.Area) (z : Region) : Option (List Line) :=
  (presentation a z).bind (List.mapM (List.mapM convertTerm))

theorem converted_ok {l : List Line} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : converted (Wire.area m r) z = some l) (f : Key → ℝ) :
    l.map (score (target (exactInputs m r)) (reversed Gate.bank) (coordinate m z f)) =
      program m r z f := by
  obtain ⟨v,hv,hl⟩ := Option.bind_eq_some_iff.mp h
  rw [← presentation_ok hm hr hv f,target_eq hm hr]
  apply travel _ hl
  intro u w hw
  unfold score
  apply congrArg List.sum
  apply travel _ hw
  intro x y he
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp he
  simp only [costAt,regular_eval (actual_ok hm hr) (balance hm r) hp]

#print axioms balance
#print axioms gap_eq
#print axioms target_eq
#print axioms converted_ok
end Erdos1020.Symbolic
