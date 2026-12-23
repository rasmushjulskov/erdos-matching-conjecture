import Erdos1020General.PocketExact

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At53

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v6 : Vector := [
  (0,18163675/81307308), (1,-225/1444), (4,-15062342/60980481),
  (3,5758343/243921924)]

theorem row6 : read 4 3 .far (cols 4) 6 = some v6 := by decide +kernel

def v146 : Vector := [
  (1,469225/1052676), (2,-105490/124659), (5,3136/6561)]

theorem row146 : read 4 3 .far (cols 4) 146 = some v146 := by decide +kernel

def v147 : Vector := [
  (2,7535/12312), (5,-56/81)]

theorem row147 : read 4 3 .far (cols 4) 147 = some v147 := by decide +kernel

def v148 : Vector := [
  (5,1)]

theorem row148 : read 4 3 .far (cols 4) 148 = some v148 := by decide +kernel

def v149 : Vector := [
  (0,454963/7105563), (1,-93845/175446), (2,42196/41553),
  (4,268948/7105563), (3,-723911/7105563), (5,-6272/10935),
  (6,-19180/41553), (7,685/1026), (8,3136/6561)]

theorem row149 : read 4 3 .far (cols 4) 149 = some v149 := by decide +kernel

def v150 : Vector := [
  (0,8809/87723), (2,-1507/2052), (4,-17618/87723),
  (3,8809/87723), (5,112/135), (6,685/1026),
  (8,-56/81)]

theorem row150 : read 4 3 .far (cols 4) 150 = some v150 := by decide +kernel

def v151 : Vector := [
  (0,253/8664), (4,253/16245), (3,-5819/129960),
  (5,-6/5), (8,1)]

theorem row151 : read 4 3 .far (cols 4) 151 = some v151 := by decide +kernel

#print axioms row6
#print axioms row146
#print axioms row147
#print axioms row148
#print axioms row149
#print axioms row150
#print axioms row151

end Erdos1020.Pocket.At53
