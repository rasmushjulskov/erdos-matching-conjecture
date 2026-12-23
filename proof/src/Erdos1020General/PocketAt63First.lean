import Erdos1020General.PocketExact

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At63

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v6 : Vector := [
  (0,58135/260642), (1,-484/3249), (4,-191699/781926),
  (3,8647/390963)]

theorem row6 : read 5 3 .far (cols 5) 6 = some v6 := by decide +kernel

def v146 : Vector := [
  (1,1936/4761), (2,-1232/1587), (5,225/529)]

theorem row146 : read 5 3 .far (cols 5) 146 = some v146 := by decide +kernel

def v147 : Vector := [
  (2,616/1035), (5,-15/23)]

theorem row147 : read 5 3 .far (cols 5) 147 = some v147 := by decide +kernel

def v148 : Vector := [
  (5,1)]

theorem row148 : read 5 3 .far (cols 5) 148 = some v148 := by decide +kernel

def v149 : Vector := [
  (0,3412220/67030119), (1,-9680/20631), (2,6160/6877),
  (4,129938/5156163), (3,-5101414/67030119), (5,-3375/6877),
  (6,-220/529), (7,44/69), (8,225/529)]

theorem row149 : read 5 3 .far (cols 5) 149 = some v149 := by decide +kernel

def v150 : Vector := [
  (0,227290/2914353), (2,-616/897), (4,-454580/2914353),
  (3,227290/2914353), (5,225/299), (6,44/69),
  (8,-15/23)]

theorem row150 : read 5 3 .far (cols 5) 150 = some v150 := by decide +kernel

def v151 : Vector := [
  (0,8624/380133), (4,392/29241), (3,-13720/380133),
  (5,-15/13), (8,1)]

theorem row151 : read 5 3 .far (cols 5) 151 = some v151 := by decide +kernel

#print axioms row6
#print axioms row146
#print axioms row147
#print axioms row148
#print axioms row149
#print axioms row150
#print axioms row151

end Erdos1020.Pocket.At63
