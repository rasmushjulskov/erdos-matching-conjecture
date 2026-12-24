import Erdos1020General.PencilFraction

/-! Exact rational comparisons with their statements over the reals. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

abbrev Wire := Link Frac.Exact

instance : Arithmetic Wire := Link.via Frac.sound

structure Check where
  code : Bool
  claim : Prop
  sound : code = true → claim

def both (a b : Check) : Check :=
  ⟨a.code && b.code, a.claim ∧ b.claim, fun h => by
    rw [Bool.and_eq_true] at h
    exact ⟨a.sound h.1,b.sound h.2⟩⟩

def either (a b : Check) : Check :=
  ⟨a.code || b.code, a.claim ∨ b.claim, fun h => by
    rw [Bool.or_eq_true] at h
    exact h.imp a.sound b.sound⟩

theorem weak_sound {f : Frac} {x : ℝ} (p : f.Exact x)
    (h : 0 < f.d ∧ f.r ≤ f.l) : 0 ≤ x := by
  have d : 0 < (f.d:ℝ) := by exact_mod_cast h.1
  apply nonneg_of_mul_nonneg_right _ d
  rw [p h.1]
  exact sub_nonneg.mpr (by exact_mod_cast h.2)

def weak (a b : Wire) : Check :=
  let v := Frac.sub b.code a.code
  ⟨decide (0 < v.d ∧ v.r ≤ v.l), a.value ≤ b.value, fun h =>
    sub_nonneg.mp (weak_sound (b.yes.sub a.yes) (of_decide_eq_true h))⟩

def strict (a b : Wire) : Check :=
  ⟨(Frac.sub b.code a.code).pos, a.value < b.value, fun h =>
    sub_pos.mp ((b.yes.sub a.yes).positive h)⟩

def equal (a b : Wire) : Check :=
  ⟨(weak a b).code && (weak b a).code, a.value = b.value, fun h => by
    rw [Bool.and_eq_true] at h
    exact le_antisymm ((weak a b).sound h.1) ((weak b a).sound h.2)⟩

scoped infixr:35 " &&ₒ " => both
scoped infixr:30 " ||ₒ " => either
scoped infix:50 " ≤ₒ " => weak
scoped infix:50 " <ₒ " => strict
scoped infix:50 " =ₒ " => equal

open scoped Arithmetic

def number (n : ℕ) : Wire := ⟨Frac.num n,n,Frac.exact_num n⟩
def exact (a b : ℕ) : Wire := number a / number b
def rounded (i : ℕ) : Wire := exact i 100000000

def twice (x : Wire) := x+x
def sqr (x : Wire) := Arithmetic.square x

end Test

#print axioms Test.weak_sound
#print axioms Test.both
#print axioms Test.weak
#print axioms Test.strict
#print axioms Test.equal
end Erdos1020.Slice.Traces.Outer
