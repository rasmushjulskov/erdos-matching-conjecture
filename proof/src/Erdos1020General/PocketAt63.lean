import Erdos1020General.PocketAt63First

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At63

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v152 : Vector := [
  (0,-764575/67030119), (1,74536/185679), (2,-47432/61893),
  (4,-205585/5156163), (3,3437180/67030119), (5,5775/13754),
  (6,220/529), (7,-44/69), (8,-225/529)]

theorem row152 : read 5 3 .far (cols 5) 152 = some v152 := by decide +kernel

def v153 : Vector := [
  (0,-112175/2914353), (2,23716/40365), (4,224350/2914353),
  (3,-112175/2914353), (5,-385/598), (6,-44/69),
  (8,15/23)]

theorem row153 : read 5 3 .far (cols 5) 153 = some v153 := by decide +kernel

def v154 : Vector := [
  (0,2156/1140399), (4,98/87723), (3,-3430/1140399),
  (5,77/78), (8,-1)]

theorem row154 : read 5 3 .far (cols 5) 154 = some v154 := by decide +kernel

def v1983 : Vector := [
  (0,49/3762), (4,-3479/3762), (3,1715/1881),
  (6,1), (8,-57/110)]

theorem row1983 : read 5 3 .far (cols 5) 1983 = some v1983 := by decide +kernel

def v2156 : Vector := [
  (0,-157/340), (4,1)]

theorem row2156 : read 5 3 .far (cols 5) 2156 = some v2156 := by decide +kernel

def v2168 : Vector := [
  (0,-9577/34000), (4,911/850), (3,-1)]

theorem row2168 : read 5 3 .far (cols 5) 2168 = some v2168 := by decide +kernel

#print axioms row152
#print axioms row153
#print axioms row154
#print axioms row1983
#print axioms row2156
#print axioms row2168

end Erdos1020.Pocket.At63
