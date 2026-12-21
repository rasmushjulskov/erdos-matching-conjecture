import Erdos1020General.WireCaps

/-! The complete alphabet of named scalar expressions in the comparison. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

inductive Key where
  | m | r | N | b | B | bt | Bt | rho | fac | lo | hi
  | D | E | Dm | Fm | dk | fk | dm | fm | newUpper | newLower | T1
  | eStar | eLo | eHi | vLo | vHi | Cu | Ju | Vmax
  | baseRate | highRate | piMin | awayMin | amplitude
  deriving DecidableEq, Repr

def original (n m r : ℕ) (z : Region) : Key → ℝ
  | .m => m
  | .r => r
  | .N => n
  | .b => lowWeight (m+1) r
  | .B => lowWeight m r
  | .bt => lowWeight (m+1) (r-1)
  | .Bt => lowWeight m (r-1)
  | .rho => rate n r
  | .fac => inflation n r
  | .lo => lo r (n-r)
  | .hi => hi r (n-r)
  | .D => failure (m+1) r
  | .E => lowerFail (m+1) r
  | .Dm => failure m r
  | .Fm => lowerFail m r
  | .dk => failure (m+1) (r-1)
  | .fk => lowerFail (m+1) (r-1)
  | .dm => failure m (r-1)
  | .fm => lowerFail m (r-1)
  | .newUpper => newUpper m (r-1)
  | .newLower => newLower m (r-1)
  | .T1 => feeLow m r
  | .eStar => eMin (m+1) r
  | .eLo => eLo (m+1) r z
  | .eHi => eHi (m+1) r z
  | .vLo => vLo (m+1) r z
  | .vHi => vHi (m+1) r z
  | .Cu => Moments.topCap n m r z
  | .Ju => baseCap n m r z
  | .Vmax => vCap m r (eLo (m+1) r z)
  | .baseRate => baseRate z
  | .highRate => highRate z
  | .piMin => piMin m
  | .awayMin => awayMin m r
  | .amplitude => amplitude m

def numeric (s : Vars) (a : Area) (z : Region) : Key → ℝ
  | .m => s.m
  | .r => s.r
  | .N => s.N
  | .b => s.b
  | .B => s.B
  | .bt => s.bt
  | .Bt => s.Bt
  | .rho => s.rho
  | .fac => s.fac
  | .lo => s.lower
  | .hi => s.higher
  | .D => avoidAt s.r s.b
  | .E => failAt s.r s.b
  | .Dm => avoidAt s.r s.B
  | .Fm => failAt s.r s.B
  | .dk => avoidAt (s.r-1) s.bt
  | .fk => failAt (s.r-1) s.bt
  | .dm => avoidAt (s.r-1) s.Bt
  | .fm => failAt (s.r-1) s.Bt
  | .newUpper => s.jump
  | .newLower => s.linkJump
  | .T1 => s.singleton
  | .eStar => s.edge
  | .eLo => s.left z
  | .eHi => s.right z
  | .vLo => s.low a z
  | .vHi => s.high z
  | .Cu => s.positive z
  | .Ju => s.negative z
  | .Vmax => s.energy z
  | .baseRate => baseRate z
  | .highRate => highRate z
  | .piMin => a.minimum s
  | .awayMin => a.away
  | .amplitude => a.multiplier

theorem Space.numeric (p : Space n m r) (z : Region) (key : Key) :
    original n m r z key = Wire.numeric (source m r) (area m r) z key := by
  have hm := p.hm
  have hr := p.hr
  have hk : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have d : 2 ≤ r := by omega
  cases key with
  | m | r | b | B | bt | Bt | baseRate | highRate => rfl
  | N => exact p.ground
  | rho => exact p.rho_eq
  | fac => exact p.fac_eq
  | lo => exact p.lo_eq
  | hi => exact p.hi_eq
  | D => exact avoidAt_eq hk d
  | E => exact failAt_eq hk d
  | Dm => exact avoidAt_eq hm d
  | Fm => exact failAt_eq hm d
  | dk | fk | dm | fm =>
    simp only [original,Wire.numeric,source,avoidAt_eq hk t,avoidAt_eq hm t,
      failAt_eq hk t,failAt_eq hm t,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  | newUpper => exact jump_eq hm hr
  | newLower => exact linkJump_eq hm hr
  | T1 => exact single_eq hm hr
  | eStar => exact omit_eq hm hr
  | eLo => exact left_eq hm hr z
  | eHi => exact right_eq hm hr z
  | vLo => exact low_eq hm hr z
  | vHi => exact high_eq hm hr z
  | Cu => exact p.positive_eq z
  | Ju => exact p.negative_eq z
  | Vmax => exact p.maximum_eq z
  | piMin => exact pi_eq
  | awayMin => exact away_eq
  | amplitude => exact amplitude_eq

theorem Space.parameters (p : Space n m r) (z : Region) {w : Inputs}
    (h : w = exactInputs m r) :
    original n m r z = Wire.numeric (fromInputs w) (area m r) z := by
  rw [h,source_eq]
  exact funext (p.numeric z)

#print axioms Space.numeric
#print axioms Space.parameters
end Erdos1020.Slice.Traces.Moments.Wire
