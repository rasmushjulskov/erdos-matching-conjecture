import Erdos1020General.PencilTile

/-! Seven rectangles covering the last quadrant. Each test is a kernel reduction. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private theorem t00 : tile 1 384 1 192 0 = true := by decide +kernel
private theorem t01 : tile 1 384 1 192 1 = true := by decide +kernel
private theorem t02 : tile 1 384 1 192 2 = true := by decide +kernel
theorem checked0 : runRect 1 1 1 384 1 192 = true := join_tile t00 t01 t02

private theorem t10 : tile 3 384 1 192 0 = true := by decide +kernel
private theorem t11 : tile 3 384 1 192 1 = true := by decide +kernel
private theorem t12 : tile 3 384 1 192 2 = true := by decide +kernel
theorem checked1 : runRect 1 1 3 384 1 192 = true := join_tile t10 t11 t12

private theorem t20 : tile 1 192 3 192 0 = true := by decide +kernel
private theorem t21 : tile 1 192 3 192 1 = true := by decide +kernel
private theorem t22 : tile 1 192 3 192 2 = true := by decide +kernel
theorem checked2 : runRect 1 1 1 192 3 192 = true := join_tile t20 t21 t22

private theorem t30 : tile 1 192 3 96 0 = true := by decide +kernel
private theorem t31 : tile 1 192 3 96 1 = true := by decide +kernel
private theorem t32 : tile 1 192 3 96 2 = true := by decide +kernel
theorem checked3 : runRect 1 1 1 192 3 96 = true := join_tile t30 t31 t32

private theorem t40 : tile 3 192 1 48 0 = true := by decide +kernel
private theorem t41 : tile 3 192 1 48 1 = true := by decide +kernel
private theorem t42 : tile 3 192 1 48 2 = true := by decide +kernel
theorem checked4 : runRect 1 1 3 192 1 48 = true := join_tile t40 t41 t42

private theorem t50 : tile 3 96 1 96 0 = true := by decide +kernel
private theorem t51 : tile 3 96 1 96 1 = true := by decide +kernel
private theorem t52 : tile 3 96 1 96 2 = true := by decide +kernel
theorem checked5 : runRect 1 1 3 96 1 96 = true := join_tile t50 t51 t52

private theorem t60 : tile 3 96 3 96 0 = true := by decide +kernel
private theorem t61 : tile 3 96 3 96 1 = true := by decide +kernel
private theorem t62 : tile 3 96 3 96 2 = true := by decide +kernel
theorem checked6 : runRect 1 1 3 96 3 96 = true := join_tile t60 t61 t62

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms checked5
#print axioms checked6
end Erdos1020.Slice.Traces.Pencil.Calc
