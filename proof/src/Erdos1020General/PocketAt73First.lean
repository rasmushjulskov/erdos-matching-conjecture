import Erdos1020General.PocketExact

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At73

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v6 : Vector := [
  (0,165931766/745453809), (1,-33124/229441), (4,-181717150/745453809),
  (3,15785384/745453809)]

theorem row6 : read 6 3 .far (cols 6) 6 = some v6 := by decide +kernel

def v146 : Vector := [
  (1,2196324/5736025), (2,-184756/251475), (5,484/1225)]

theorem row146 : read 6 3 .far (cols 6) 146 = some v146 := by decide +kernel

def v147 : Vector := [
  (2,4199/7185), (5,-22/35)]

theorem row147 : read 6 3 .far (cols 6) 147 = some v147 := by decide +kernel

def v148 : Vector := [
  (5,1)]

theorem row148 : read 6 3 .far (cols 6) 148 = some v148 := by decide +kernel

def v149 : Vector := [
  (0,47460699/1124260900), (1,-4941729/11472050), (2,138567/167650),
  (4,62388661/3372782700), (3,-102385379/1686391350), (5,-1089/2450),
  (6,-32604/83825), (7,1482/2395), (8,484/1225)]

theorem row149 : read 6 3 .far (cols 6) 149 = some v149 := by decide +kernel

def v150 : Vector := [
  (0,2049993/32121740), (2,-12597/19160), (4,-2049993/16060870),
  (3,2049993/32121740), (5,99/140), (6,1482/2395),
  (8,-22/35)]

theorem row150 : read 6 3 .far (cols 6) 150 = some v150 := by decide +kernel

def v151 : Vector := [
  (0,17017/917764), (4,21505/1835528), (3,-55539/1835528),
  (5,-9/8), (8,1)]

theorem row151 : read 6 3 .far (cols 6) 151 = some v151 := by decide +kernel

#print axioms row6
#print axioms row146
#print axioms row147
#print axioms row148
#print axioms row149
#print axioms row150
#print axioms row151

end Erdos1020.Pocket.At73
