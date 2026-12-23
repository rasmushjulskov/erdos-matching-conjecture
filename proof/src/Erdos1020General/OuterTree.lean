import Erdos1020General.OuterRootChecks

/-! A checked binary subdivision. The zero ceiling always means no upper restriction. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Ticket where
  e : Entry
  zs : List Slot
  pass : run e.q e.window zs = true

inductive Tree where
  | leaf (t : Ticket)
  | mass (cut : Wire) (left right : Tree)
  | share (cut : Wire) (left right : Tree)
  | variance (cut : Wire) (left right : Tree)

def box : Slab Wire :=
  ⟨exact 1 25,exact 13001 50000,rounded 0,rounded 100000000,rounded 0,rounded 0⟩

open scoped Arithmetic in
def inside (a b : Slab Wire) : Check :=
  b.L ≤ₒ a.L &&ₒ a.W ≤ₒ b.W &&ₒ b.s ≤ₒ a.s &&ₒ a.S ≤ₒ b.S &&ₒ b.lo ≤ₒ a.lo &&ₒ
    (b.hi =ₒ 0 ||ₒ (0 <ₒ a.hi &&ₒ a.hi ≤ₒ b.hi))

def verifyBox (i j : ℕ) (b : Slab Wire) : Tree → Bool
  | .leaf t => (inside b t.e.b).code && (axis i j t.e.d).code && inputs t.e
  | .mass c l r => verifyBox i j {b with W := c} l && verifyBox i j {b with L := c} r
  | .share c l r => verifyBox i j {b with S := c} l && verifyBox i j {b with s := c} r
  | .variance c l r => (strict (rounded 0) c).code &&
      verifyBox i j {b with hi := c} l && verifyBox i j {b with lo := c} r

def Assigned (i j r : ℕ) (v : Report) (V : ℝ) :=
  ∃ t : Ticket, (axis i j t.e.d).code = true ∧ inputs t.e = true ∧
    Fits t.e.b.read v ∧ RangeAt t.e.b.read r v V

variable {i j : ℕ} {a b : Slab Wire} {v : Report} {V : ℝ}

theorem contained (f : Fits a.read v) (u : RangeAt a.read r v V)
    (p : 0 ≤ R r*v.w) (h : (inside a b).code = true) :
    Fits b.read v ∧ RangeAt b.read r v V := by
  obtain ⟨l,w,s,t,x,y⟩ := (inside a b).sound h
  refine ⟨⟨le_trans l f.1,f.2.1.trans w,le_trans s f.2.2.1,f.2.2.2.trans t⟩,
    le_trans (mul_le_mul_of_nonneg_right x p) u.1,?_⟩
  rcases y with g|⟨q,e⟩
  · exact Or.inl g
  exact Or.inr ((u.2.resolve_left (ne_of_gt q)).trans (mul_le_mul_of_nonneg_right e p))

theorem assigned {z : Tree} (p : 0 ≤ R r*v.w) (t : verifyBox i j b z = true)
    (f : Fits b.read v) (a : RangeAt b.read r v V) : Assigned i j r v V := by
  induction z generalizing b with
  | leaf k =>
    rw [verifyBox,Bool.and_eq_true,Bool.and_eq_true] at t
    exact ⟨k,t.1.2,t.2,contained f a p t.1.1⟩
  | mass c l u il iu =>
    rw [verifyBox,Bool.and_eq_true] at t
    rcases le_total v.w c.value with x|x
    · exact il t.1 ⟨f.1,x,f.2.2⟩ a
    · exact iu t.2 ⟨x,f.2⟩ a
  | share c l u il iu =>
    rw [verifyBox,Bool.and_eq_true] at t
    rcases le_total v.s c.value with x|x
    · exact il t.1 ⟨f.1,f.2.1,f.2.2.1,x⟩ a
    · exact iu t.2 ⟨f.1,f.2.1,x,f.2.2.2⟩ a
  | variance c l u il iu =>
    rw [verifyBox,Bool.and_eq_true,Bool.and_eq_true] at t
    rcases le_total V (c.value*(R r*v.w)) with x|x
    · exact il t.1.2 f ⟨a.1,Or.inr x⟩
    · exact iu t.2 f ⟨x,a.2⟩

theorem dispatch {z : Tree} (t : verifyBox i j box z = true) (h : Budget m r v)
    (s : 0 ≤ V) : Assigned i j r v V := by
  have p := mul_pos (Rpos h.hr) (lt_trans (by norm_num) h.window.1)
  apply assigned p.le t
  · have x : box.read.L = 1/25 := by change ((1:ℕ):ℝ) / ((25:ℕ):ℝ) = _; norm_num
    have y : box.read.W = 13001/50000 := by
      change ((13001:ℕ):ℝ) / ((50000:ℕ):ℝ) = _; norm_num
    have a : box.read.s = 0 := by change ((0:ℕ):ℝ)/((100000000:ℕ):ℝ) = _; norm_num
    have b : box.read.S = 1 := by change ((100000000:ℕ):ℝ)/((100000000:ℕ):ℝ) = _; norm_num
    rw [Fits,x,y,a,b]
    exact ⟨h.window.1.le,h.window.2,h.fees.2.2⟩
  · have a : box.read.lo = 0 := by change ((0:ℕ):ℝ)/((100000000:ℕ):ℝ) = _; norm_num
    have b : box.read.hi = 0 := a
    rw [RangeAt,a,zero_mul]
    exact ⟨s,Or.inl b⟩

end Test

#print axioms Test.contained
#print axioms Test.assigned
#print axioms Test.dispatch
end Erdos1020.Slice.Traces.Outer
