import Erdos1020General.WireAreas

/-! The three scalar tests for using the reduced absolute bounds on a piece. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def Vars.scale (s : Vars) := s.N/(s.N-s.r+1)

def Vars.positive (s : Vars) (z : Region) :=
  s.fac*(s.B-(s.B-s.b)*(1-s.right z))/s.b -
    s.fac*s.B*(1/s.r)*(1-(1-s.b)*(1-s.left z))*s.scale/s.b

def Vars.negative (s : Vars) (z : Region) :=
  let c := (1-s.B+s.B*(1/s.r))*(1-s.b)*s.scale
  s.fac*(1-s.B+(s.B-s.b-c)*(1-s.right z))/s.b

def Vars.energy (s : Vars) (z : Region) :=
  ((1-s.b)*s.b+(s.B-s.b)^2)*(1-s.left z)/(s.b*s.b)

def Vars.tests (s : Vars) (z : Region) (C V : ℝ) :=
  s.positive z ≤ C ∧ s.negative z ≤ C ∧ (s.high z ≤ V ∨ s.energy z ≤ V)

namespace Space
variable (p : Space n m r)
include p

theorem scale_eq : siteScale n r = (source m r).scale := by
  rw [siteScale,extensions,p.ground]
  rfl

theorem positive_eq (z : Region) :
    Moments.topCap n m r z = (source m r).positive z := by
  rw [Moments.topCap,posCap,left_eq p.hm p.hr,right_eq p.hm p.hr,p.fac_eq,p.scale_eq,
    upWeight,upWeight,sub_sub_cancel]
  rfl

theorem negative_eq (z : Region) :
    baseCap n m r z = (source m r).negative z := by
  rw [baseCap,negCap,siteSlope,right_eq p.hm p.hr,p.fac_eq,p.scale_eq,upWeight,upWeight]
  rfl

theorem maximum_eq (z : Region) :
    vCap m r (eLo (m+1) r z) = (source m r).energy z := by
  rw [vCap,left_eq p.hm p.hr]
  rfl

theorem sharper_iff (z : Region) (C V : ℝ) :
    Sharpen n m r z C V ↔ (source m r).tests z C V := by
  rw [Vars.tests,← p.positive_eq,← p.negative_eq,← p.maximum_eq,← high_eq p.hm p.hr]
  exact ⟨fun h => ⟨h.pos,h.neg,h.variance⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem caps_iff (z : Region) :
    CheckedCaps m r z ↔ (area m r ≠ .four →
      (source m r).tests z (Draw.values (m+1) r z).cap (Draw.values (m+1) r z).variance) := by
  rw [← p.sharper_iff,Ne,area_four,show ¬m ≤ 3 ↔ 4 ≤ m by omega,p.size]
  rfl

end Space

#print axioms Space.scale_eq
#print axioms Space.positive_eq
#print axioms Space.negative_eq
#print axioms Space.maximum_eq
#print axioms Space.sharper_iff
#print axioms Space.caps_iff
end Erdos1020.Slice.Traces.Moments.Wire
