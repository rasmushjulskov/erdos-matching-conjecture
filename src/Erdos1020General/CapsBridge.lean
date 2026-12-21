import Erdos1020General.CapsProgram

/-! Relate the reciprocal coordinates and the rational data to the real point caps. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

open EMC
variable {n m r : ℕ}

theorem recip (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    inflation n r = fact (exactInputs m r) ∧ siteScale n r = scale (exactInputs m r) := by
  have p : Wire.Space n m r := ⟨hm,hr,pop⟩
  have u : (0:ℝ) < (m:ℝ) := by positivity
  have v : (0:ℝ) < (r:ℝ) := by positivity
  have e := p.room
  have d : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast (show r < n by omega))
  rw [p.ground] at d
  simp only [p.fac_eq,p.scale_eq,Wire.Vars.fac,Wire.Vars.scale,Wire.Vars.N,Wire.source,
    fact,scale,exactInputs,reciprocal] at d ⊢
  have g : 0 < 1-1/(m:ℝ)*(1/(r:ℝ)) :=
    sub_pos.mpr ((mul_lt_of_lt_one_right (rec_pos (by omega : 1 ≤ m))
      (rec_lt (by omega : 2 ≤ r))).trans (rec_lt hm))
  constructor
  · rw [div_eq_div_iff d.ne' g.ne']
    field_simp
    ring
  rw [div_eq_iff (by linarith : ((m:ℝ)+1)*r-1-r+1 ≠ 0)]
  field_simp
  ring

theorem upper_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (u v : ℝ) :
    posCap n m r u v = upper (exactInputs m r) u v := by
  rw [posCap,(recip hm hr pop).1,(recip hm hr pop).2,upWeight,sub_sub_cancel,upWeight]
  rfl

theorem lower_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (v : ℝ) :
    negCap n m r v = lower (exactInputs m r) v := by
  rw [negCap,siteSlope,(recip hm hr pop).1,(recip hm hr pop).2,upWeight,upWeight]
  rfl

theorem energy_eq (u : ℝ) : vCap m r u = maxV (exactInputs m r) u := rfl

noncomputable def width (c : Bool) : Region → ℝ
  | .far => 4/3
  | _ => radius c

noncomputable def limit : Region → ℝ
  | .low => 1
  | .high => 9/5
  | .middle => 8/5
  | _ => 5/4

def choice (m r : ℕ) := decide (25 ≤ m+1 ∧ 24 ≤ r)

theorem data_eq (hm : 4 ≤ m) (r : ℕ) (z : Region) :
    ((Draw.values (m+1) r z).cap:ℝ) = width (choice m r) z ∧
    ((Draw.values (m+1) r z).variance:ℝ) = limit z := by
  have t : ¬ m+1 ≤ 4 := by omega
  by_cases a : 25 ≤ m+1 ∧ 24 ≤ r <;> cases z <;>
    simp only [Draw.values,Draw.numberFor,choice,t,a,ite_false] <;>
    norm_num [Draw.profile,width,radius,limit]

#print axioms recip
#print axioms upper_eq
#print axioms lower_eq
#print axioms energy_eq
#print axioms data_eq
end Erdos1020.Slice.Traces.Pencil.Calc.Caps
