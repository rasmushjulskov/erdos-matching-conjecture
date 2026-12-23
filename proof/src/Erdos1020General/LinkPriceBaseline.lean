import Erdos1020General.LinkPriceCase

/-! A common certificate excludes the ordinary interval without a
polygon. This proves the entire stated result for rank three. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Pencil.Calc
attribute [local instance] reals
variable {M T : Row n} {z : Axis ℝ} {b : Fees ℝ} {c : LineData ℝ} {P : ℝ}
open Traces.Outer.Test
variable {k i j : ℕ}

structure Baseline where
  z : Axis Wire
  b : Fees Wire
  c : LineData Wire

open scoped Arithmetic in
def startAt (i : ℕ) (u : Baseline) : Wire := if i = 3 then u.z.el else 27/100

def Baseline.check (u : Baseline) (k i j : ℕ) :=
  (checkPlace k i j u.z).code && (checkCheckedFees u.z u.b).code &&
    (checkCheckedLine u.z u.b u.c).code && (checkCheckedStart u.z u.c (startAt i u)).code

theorem Baseline.use {u : Baseline} (chk : u.check k i j = true)
    (hk : 49 ≤ k) (hm : k ≤ m) (hi : 3 ≤ i) (d : Cuts i j r)
    (q : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r)
    (l : eMin (m+1) r+1/10 ≤ excess r G H) (h : excess r G H ≤ eMin (m+1) r+3/10) :
    i ≠ 3 ∧ excess r G H < 27/100 ∧
    ∃ a P, Situation m r M T G H a u.z.read u.b.read u.c.read P := by
  simp only [Baseline.check,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨s,t⟩,w⟩,y⟩ := chk
  have v := place hk hm hi d s
  have f := CheckedFees.sound _ _ ((checkCheckedFees _ _).sound t)
  have g := CheckedLine.sound _ _ _ ((checkCheckedLine _ _ _).sound w)
  have x := CheckedStart.sound _ _ _ ((checkCheckedStart _ _ _).sound y)
  obtain ⟨a,P,z⟩ := situation q o ls v f g x l h
  have b : excess r G H < (startAt i u).value := lt_of_not_ge (z.ordinary x)
  rw [startAt] at b
  split_ifs at b with e
  · exact False.elim (not_lt.mpr z.box.l b)
  exact ⟨e,b,a,P,z⟩

theorem Baseline.three {u : Baseline} (chk : u.check 49 3 3 = true)
    (hm : 49 ≤ m) (q : Frame m 3 M T) (o : OnLine (m+1) 3 G H) (ls : LSStatement m 3)
    (l : eMin (m+1) 3+1/10 ≤ excess 3 G H) (h : excess 3 G H ≤ eMin (m+1) 3+3/10) : False :=
  (use chk le_rfl hm le_rfl ⟨le_rfl,Or.inr le_rfl⟩ q o ls l h).1 rfl

#print axioms Baseline.use
#print axioms Baseline.three
end Erdos1020.Slice.LinkPrice
