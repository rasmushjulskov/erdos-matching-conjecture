import Erdos1020General.PencilLine
import Erdos1020General.PencilGrid

/-! Kernel computation of both infinite strips. Twelve horizontal intervals are bisected. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem x3 : xCheck 3 = true := by decide +kernel
private theorem x4 : xCheck 4 = true := by decide +kernel
private theorem x5 : xCheck 5 = true := by decide +kernel
private theorem x6 : xCheck 6 = true := by decide +kernel
private theorem x7 : xCheck 7 = true := by decide +kernel
private theorem x8 : xCheck 8 = true := by decide +kernel
private theorem x9 : xCheck 9 = true := by decide +kernel
private theorem x10 : xCheck 10 = true := by decide +kernel
private theorem x11 : xCheck 11 = true := by decide +kernel
private theorem x12 : xCheck 12 = true := by decide +kernel
private theorem x13 : xCheck 13 = true := by decide +kernel
private theorem x14 : xCheck 14 = true := by decide +kernel
private theorem x15 : xCheck 15 = true := by decide +kernel
private theorem x16 : xCheck 16 = true := by decide +kernel
private theorem x17 : xCheck 17 = true := by decide +kernel
private theorem x18 : xCheck 18 = true := by decide +kernel
private theorem x19 : xCheck 19 = true := by decide +kernel
private theorem x20 : xCheck 20 = true := by decide +kernel
private theorem x21 : xCheck 21 = true := by decide +kernel
private theorem x22 : xCheck 22 = true := by decide +kernel
private theorem x23 : xCheck 23 = true := by decide +kernel

theorem x_checked (r : ℕ) (h : 3 ≤ r) (u : r < 24) : xCheck r = true := by
  interval_cases r
  · exact x3
  · exact x4
  · exact x5
  · exact x6
  · exact x7
  · exact x8
  · exact x9
  · exact x10
  · exact x11
  · exact x12
  · exact x13
  · exact x14
  · exact x15
  · exact x16
  · exact x17
  · exact x18
  · exact x19
  · exact x20
  · exact x21
  · exact x22
  · exact x23

private theorem y2 : yCheck 2 = true := by decide +kernel
private theorem y3 : yCheck 3 = true := by decide +kernel
private theorem y4 : yCheck 4 = true := by decide +kernel
private theorem y5 : yCheck 5 = true := by decide +kernel
private theorem y6 : yCheck 6 = true := by decide +kernel
private theorem y7 : yCheck 7 = true := by decide +kernel
private theorem y8 : yCheck 8 = true := by decide +kernel
private theorem y9 : yCheck 9 = true := by decide +kernel
private theorem y10 : yCheck 10 = true := by decide +kernel
private theorem y11 : yCheck 11 = true := by decide +kernel
private theorem y12 : yCheck 12 = true := by decide +kernel
private theorem y13 : yCheck 13 = true := by decide +kernel
private theorem y14 : yCheck 14 = true := by decide +kernel
private theorem y15 : yCheck 15 = true := by decide +kernel
private theorem y16 : yCheck 16 = true := by decide +kernel
private theorem y17 : yCheck 17 = true := by decide +kernel
private theorem y18 : yCheck 18 = true := by decide +kernel
private theorem y19 : yCheck 19 = true := by decide +kernel
private theorem y20 : yCheck 20 = true := by decide +kernel
private theorem y21 : yCheck 21 = true := by decide +kernel
private theorem y22 : yCheck 22 = true := by decide +kernel
private theorem y23 : yCheck 23 = true := by decide +kernel

theorem y_checked (m : ℕ) (h : 2 ≤ m) (u : m < 24) : yCheck m = true := by
  interval_cases m
  · exact y2
  · exact y3
  · exact y4
  · exact y5
  · exact y6
  · exact y7
  · exact y8
  · exact y9
  · exact y10
  · exact y11
  · exact y12
  · exact y13
  · exact y14
  · exact y15
  · exact y16
  · exact y17
  · exact y18
  · exact y19
  · exact y20
  · exact y21
  · exact y22
  · exact y23

theorem except_corner {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) (h : m < 24 ∨ r < 24) :
    Signs (exactInputs m r) := by
  rcases Nat.lt_or_ge m 24 with a|a
  · rcases Nat.lt_or_ge r 24 with b|b
    · exact Frac.finite hm hr a b
    exact y_valid hm b (y_checked m hm a)
  exact x_valid a hr (x_checked r hr (by omega))

theorem failed_unsplit : runX 2 3 1 48 = false := by decide +kernel

#print axioms x_checked
#print axioms y_checked
#print axioms except_corner
#print axioms failed_unsplit
end Erdos1020.Slice.Traces.Pencil.Calc
