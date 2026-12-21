import Erdos1020General.WireSample

/-! The same five cases cover three and four rows together, the finite table, lines and corner. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

inductive Area where
  | four | grid | x | y | corner
  deriving DecidableEq, Repr

def area (m r : ℕ) : Area :=
  if m ≤ 3 then .four else if 24 ≤ m then
    if 24 ≤ r then .corner else .x
  else if 24 ≤ r then .y else .grid

def Area.minimum (a : Area) (s : Vars) : ℝ :=
  if a = .four then 1/25 else 1/(2*(s.m+1))

def Area.away : Area → ℝ
  | .four => 1/30
  | .corner | .y => 1/20
  | _ => 1/25

def Area.multiplier (a : Area) : ℝ := if a = .four then 1 else 3/4

def Area.floor (a : Area) : ℝ := if a = .corner then 1/16 else 1/1000

theorem area_four : area m r = .four ↔ m ≤ 3 := by
  unfold area
  split_ifs <;> simp_all

theorem area_corner : area m r = .corner ↔ 25 ≤ m+1 ∧ 24 ≤ r := by
  unfold area
  split_ifs <;> simp <;> omega

theorem pi_eq : piMin m = (area m r).minimum (source m r) := by
  simp only [Area.minimum,area_four,source,piMin]

theorem away_eq : awayMin m r = (area m r).away := by
  unfold awayMin area
  split_ifs <;> rfl

theorem amplitude_eq : amplitude m = (area m r).multiplier := by
  simp only [amplitude,Area.multiplier,area_four]

theorem floor_eq : floorV (m+1) r = (area m r).floor := by
  simp only [floorV,Area.floor,area_corner]

def Vars.edge (s : Vars) := failAt s.r s.b - avoidAt s.r s.b

def Vars.left (s : Vars) : Region → ℝ
  | .middle => s.edge+1/10
  | .far => s.edge+3/10
  | _ => s.edge

def Vars.right (s : Vars) : Region → ℝ
  | .middle => s.edge+3/10
  | .far => 61/100
  | _ => s.edge+1/10

def Vars.star (s : Vars) :=
  let x := 1/s.m
  let y := 1/s.r
  let a := 1+x*(1-y)
  let d := avoidAt s.r s.b
  let f := failAt s.r s.b
  let c := (a-x*y)/(a-x)*(d+s.B*y*f-s.B*y*f*a)/s.b
  (a-x)/(a*(a-x*y))*c^2*(1+y/((1+x)*(1-y)))

def Vars.low (s : Vars) (a : Area) : Region → ℝ
  | .low => a.floor
  | .high => 11/10*s.star
  | .small | .medium | .large => 17/20*s.star
  | _ => 1/1000

def Vars.high (s : Vars) : Region → ℝ
  | .low => 17/20*s.star
  | .small | .medium | .large => 11/10*s.star
  | _ => 9/4

theorem left_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    eLo (m+1) r z = (source m r).left z := by
  cases z <;> simp only [eLo,omit_eq hm hr,Vars.left,Vars.edge,source]

theorem right_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    eHi (m+1) r z = (source m r).right z := by
  cases z <;> simp only [eHi,omit_eq hm hr,Vars.right,Vars.edge,source]

theorem star_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (coordinates (m+1) r (∅ : Family ((m+1)*r-1)) (fun _ => 0)).vStar =
      (source m r).star := by
  have k := (show 2 ≤ m+1 by omega)
  have t := (show 2 ≤ r by omega)
  simp only [Vars.star,source,coordinates,Nat.add_sub_cancel,← avoidAt_eq k t,← failAt_eq k t,
    lowerFail]

theorem low_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    vLo (m+1) r z = (source m r).low (area m r) z := by
  cases z <;> simp only [vLo,floor_eq,star_eq hm hr,Vars.low]

theorem high_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    vHi (m+1) r z = (source m r).high z := by
  cases z <;> simp only [vHi,star_eq hm hr,Vars.high]

#print axioms area_four
#print axioms area_corner
#print axioms pi_eq
#print axioms away_eq
#print axioms floor_eq
#print axioms star_eq
#print axioms low_eq
#print axioms high_eq
end Erdos1020.Slice.Traces.Moments.Wire
