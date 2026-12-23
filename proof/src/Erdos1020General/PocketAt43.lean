import Erdos1020General.PocketExact

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At43

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v6 : Vector := [
  (0,2214744/9928801), (1,-3136/18769), (4,-2475320/9928801),
  (3,260576/9928801)]

theorem row6 : read 3 3 .far (cols 3) 6 = some v6 := by decide +kernel

def v16 : Vector := [
  (1,1658944/3171961), (2,-206080/208377), (5,100/169)]

theorem row16 : read 3 3 .far (cols 3) 16 = some v16 := by decide +kernel

def v17 : Vector := [
  (2,10304/16029), (5,-10/13)]

theorem row17 : read 3 3 .far (cols 3) 17 = some v17 := by decide +kernel

def v18 : Vector := [
  (5,1)]

theorem row18 : read 3 3 .far (cols 3) 18 = some v18 := by decide +kernel

def v19 : Vector := [
  (0,272160/3171961), (1,-2132928/3171961), (2,29440/23153),
  (4,646720/9515883), (3,-1463200/9515883), (5,-900/1183),
  (6,-12880/23153), (7,1288/1781), (8,100/169)]

theorem row19 : read 3 3 .far (cols 3) 19 = some v19 := by decide +kernel

def v20 : Vector := [
  (0,34560/243997), (2,-1472/1781), (4,-69120/243997),
  (3,34560/243997), (5,90/91), (6,1288/1781),
  (8,-10/13)]

theorem row20 : read 3 3 .far (cols 3) 20 = some v20 := by decide +kernel

def v21 : Vector := [
  (0,768/18769), (4,2400/131383), (3,-7776/131383),
  (5,-9/7), (8,1)]

theorem row21 : read 3 3 .far (cols 3) 21 = some v21 := by decide +kernel

def v22 : Vector := [
  (0,-16632/3171961), (1,4739840/9515883), (2,-588800/625131),
  (4,-294440/3171961), (3,311072/3171961), (5,2000/3549),
  (6,12880/23153), (7,-1288/1781), (8,-100/169)]

theorem row22 : read 3 3 .far (cols 3) 22 = some v22 := by decide +kernel

def v23 : Vector := [
  (0,-14904/243997), (2,29440/48087), (4,29808/243997),
  (3,-14904/243997), (5,-200/273), (6,-1288/1781),
  (8,10/13)]

theorem row23 : read 3 3 .far (cols 3) 23 = some v23 := by decide +kernel

def v24 : Vector := [
  (0,128/18769), (4,400/131383), (3,-1296/131383),
  (5,20/21), (8,-1)]

theorem row24 : read 3 3 .far (cols 3) 24 = some v24 := by decide +kernel

def v1853 : Vector := [
  (0,738/22057), (4,-17505/22057), (3,729/959),
  (6,1), (8,-137/168)]

theorem row1853 : read 3 3 .far (cols 3) 1853 = some v1853 := by decide +kernel

def v2026 : Vector := [
  (0,-31/66), (4,1)]

theorem row2026 : read 3 3 .far (cols 3) 2026 = some v2026 := by decide +kernel

def v2038 : Vector := [
  (0,-1891/6600), (4,3563/3300), (3,-1)]

theorem row2038 : read 3 3 .far (cols 3) 2038 = some v2038 := by decide +kernel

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

end Erdos1020.Pocket.At43
