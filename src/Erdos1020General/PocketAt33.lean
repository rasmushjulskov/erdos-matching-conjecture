import Erdos1020General.PocketExact

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At33

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v6 : Vector := [
  (0,1040/4761), (1,-100/529), (4,-1585/6348),
  (3,595/19044)]

theorem row6 : read 2 3 .far (cols 2) 6 = some v6 := by decide +kernel

def v16 : Vector := [
  (1,400/529), (2,-100/69), (5,1)]

theorem row16 : read 2 3 .far (cols 2) 16 = some v16 := by decide +kernel

def v17 : Vector := [
  (2,50/69), (5,-1)]

theorem row17 : read 2 3 .far (cols 2) 17 = some v17 := by decide +kernel

def v18 : Vector := [
  (5,1)]

theorem row18 : read 2 3 .far (cols 2) 18 = some v18 := by decide +kernel

def v19 : Vector := [
  (0,65/529), (1,-600/529), (2,50/23),
  (4,100/529), (3,-165/529), (5,-3/2),
  (6,-20/23), (7,20/23), (8,1)]

theorem row19 : read 2 3 .far (cols 2) 19 = some v19 := by decide +kernel

def v20 : Vector := [
  (0,130/529), (2,-25/23), (4,-260/529),
  (3,130/529), (5,3/2), (6,20/23),
  (8,-1)]

theorem row20 : read 2 3 .far (cols 2) 20 = some v20 := by decide +kernel

def v21 : Vector := [
  (0,325/4761), (4,65/3174), (3,-845/9522),
  (5,-3/2), (8,1)]

theorem row21 : read 2 3 .far (cols 2) 21 = some v21 := by decide +kernel

def v22 : Vector := [
  (0,65/1587), (1,1000/1587), (2,-250/207),
  (4,-120/529), (3,295/1587), (5,5/6),
  (6,20/23), (7,-20/23), (8,-1)]

theorem row22 : read 2 3 .far (cols 2) 22 = some v22 := by decide +kernel

def v23 : Vector := [
  (0,-130/1587), (2,125/207), (4,260/1587),
  (3,-130/1587), (5,-5/6), (6,-20/23),
  (8,1)]

theorem row23 : read 2 3 .far (cols 2) 23 = some v23 := by decide +kernel

def v24 : Vector := [
  (0,325/14283), (4,65/9522), (3,-845/28566),
  (5,5/6), (8,-1)]

theorem row24 : read 2 3 .far (cols 2) 24 = some v24 := by decide +kernel

def v1853 : Vector := [
  (0,13/184), (4,-377/552), (3,169/276),
  (6,1), (8,-23/20)]

theorem row1853 : read 2 3 .far (cols 2) 1853 = some v1853 := by decide +kernel

def v2026 : Vector := [
  (0,-67/140), (4,1)]

theorem row2026 : read 2 3 .far (cols 2) 2026 = some v2026 := by decide +kernel

def v2038 : Vector := [
  (0,-4087/14000), (4,381/350), (3,-1)]

theorem row2038 : read 2 3 .far (cols 2) 2038 = some v2038 := by decide +kernel

#print axioms row6
#print axioms row16
#print axioms row17
#print axioms row18
#print axioms row19
#print axioms row20
#print axioms row21
#print axioms row22
#print axioms row23
#print axioms row24
#print axioms row1853
#print axioms row2026
#print axioms row2038

end Erdos1020.Pocket.At33
