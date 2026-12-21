import Erdos1020General.ReduceAll
import Erdos1020General.ParamInputs

/-! Primitive real variables and the range on which all the symbolic expressions are read. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

structure Vars where
  m : ℝ
  r : ℝ
  b : ℝ
  B : ℝ
  bt : ℝ
  Bt : ℝ

def source (m r : ℕ) : Vars :=
  ⟨m,r,lowWeight (m+1) r,lowWeight m r,lowWeight (m+1) (r-1),lowWeight m (r-1)⟩

def fromInputs (i : Inputs) : Vars := ⟨1/i.x,1/i.y,i.b,i.B,i.bt,i.Bt⟩

def Inside (t : ℝ) := 0 < t ∧ t < 1

structure Safe (s : Vars) : Prop where
  hm : 2 ≤ s.m
  hr : 3 ≤ s.r
  b : Inside s.b
  B : Inside s.B
  bt : Inside s.bt
  Bt : Inside s.Bt

theorem inside (hk : 2 ≤ k) (hr : 2 ≤ r) : Inside (lowWeight k r) := by
  exact ⟨low_pos hk hr,sub_pos.mp (up_pos hk hr)⟩

theorem safe (hm : 2 ≤ m) (hr : 3 ≤ r) : Safe (source m r) := by
  refine ⟨?_,?_,inside (by omega) (by omega),inside hm (by omega),
    inside (by omega) (by omega),inside hm (by omega)⟩
  · exact (show (2:ℝ) ≤ m by exact_mod_cast hm)
  exact (show (3:ℝ) ≤ r by exact_mod_cast hr)

theorem source_eq (m r : ℕ) : fromInputs (exactInputs m r) = source m r := by
  simp [fromInputs,exactInputs,reciprocal,source]

def Vars.N (s : Vars) := (s.m+1)*s.r-1
def Vars.rho (s : Vars) := s.r / (s.N-s.r)
def Vars.fac (s : Vars) := (s.N-1)/(s.N-s.r)
def Vars.lower (s : Vars) := (s.r-1)/(s.N-s.r-1)
def Vars.higher (s : Vars) := s.lower*((s.r-2)/(s.N-s.r-2))

structure Space (n m r : ℕ) : Prop where
  hm : 2 ≤ m
  hr : 3 ≤ r
  size : n = (m+1)*r-1

namespace Space
variable (p : Space n m r)
include p

theorem ground : (n:ℝ) = (source m r).N := by
  have a := p.hm
  have b := p.hr
  have c : 1 ≤ (m+1)*r := Nat.mul_pos (by omega) (by omega)
  rw [p.size,Nat.cast_sub c,Nat.cast_mul,Nat.cast_succ,Nat.cast_one]
  rfl

theorem room : 8 ≤ n ∧ 5 ≤ n-r ∧ 6 ≤ n-m := by
  have h := p.hm
  have g := p.hr
  have a := Nat.mul_le_mul_right r h
  have b := Nat.mul_le_mul_left m g
  have c := p.size
  rw [Nat.succ_mul] at c
  omega

theorem rho_eq : rate n r = (source m r).rho := by
  have a := p.room
  rw [rate,Nat.cast_sub (by omega : r ≤ n),p.ground]
  rfl

theorem fac_eq : inflation n r = (source m r).fac := by
  rw [inflation,p.ground]
  rfl

theorem lo_eq : lo r (n-r) = (source m r).lower := by
  have a := p.room
  have b := p.hr
  rw [lo,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 1 ≤ n-r),
    Nat.cast_sub (by omega : r ≤ n),Nat.cast_one,p.ground]
  rfl

theorem hi_eq : hi r (n-r) = (source m r).higher := by
  have a := p.room
  have b := p.hr
  rw [hi,p.lo_eq,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_sub (by omega : 2 ≤ n-r),
    Nat.cast_sub (by omega : r ≤ n),Nat.cast_ofNat,p.ground]
  rfl

theorem change_eq : (exactInputs m r).change = ((source m r).B-(source m r).b)/(source m r).rho := by
  rw [← p.rho_eq,p.size]
  rfl

end Space

#print axioms safe
#print axioms source_eq
#print axioms Space.ground
#print axioms Space.room
#print axioms Space.lo_eq
#print axioms Space.hi_eq
#print axioms Space.change_eq
end Erdos1020.Slice.Traces.Moments.Wire
