import Erdos1020General.PocketAt53First

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At53

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v152 : Vector := [
  (0,-155411/14211126), (1,1032295/2368521), (2,-928312/1121931),
  (4,-400168/7105563), (3,955747/14211126), (5,137984/295245),
  (6,19180/41553), (7,-685/1026), (8,-3136/6561)]

theorem row152 : read 4 3 .far (cols 4) 152 = some v152 := by decide +kernel

def v153 : Vector := [
  (0,-23/486), (2,16577/27702), (4,23/243),
  (3,-23/486), (5,-2464/3645), (6,-685/1026),
  (8,56/81)]

theorem row153 : read 4 3 .far (cols 4) 153 = some v153 := by decide +kernel

def v154 : Vector := [
  (0,253/77976), (4,253/146205), (3,-5819/1169640),
  (5,44/45), (8,-1)]

theorem row154 : read 4 3 .far (cols 4) 154 = some v154 := by decide +kernel

def v1983 : Vector := [
  (0,18469/937080), (4,-101959/117135), (3,5819/6840),
  (6,1), (8,-19/30)]

theorem row1983 : read 4 3 .far (cols 4) 1983 = some v1983 := by decide +kernel

def v2156 : Vector := [
  (0,-423/910), (4,1)]

theorem row2156 : read 4 3 .far (cols 4) 2156 = some v2156 := by decide +kernel

def v2168 : Vector := [
  (0,-25803/91000), (4,9781/9100), (3,-1)]

theorem row2168 : read 4 3 .far (cols 4) 2168 = some v2168 := by decide +kernel

#print axioms row152
#print axioms row153
#print axioms row154
#print axioms row1983
#print axioms row2156
#print axioms row2168

end Erdos1020.Pocket.At53
