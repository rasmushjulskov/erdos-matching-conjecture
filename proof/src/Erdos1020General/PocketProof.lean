import Erdos1020General.PocketAt33
import Erdos1020General.PocketAt43
import Erdos1020General.PocketAt53
import Erdos1020General.PocketAt63
import Erdos1020General.PocketAt73
import Erdos1020General.PocketPay

/-! Exact sparse exclusions. All the nonconstant columns cancel. -/

namespace Erdos1020.Pocket
open Slice.Traces.Moments

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace At33

def factors : List Factor := [
  .single 6 1 212520,
  .pair 16 85560 (-193200) 113850,
  .pair 19 48645 (-128340) 91080,
  .pair 22 48645 128340 91080,
  .single 1853 6 223200,
  .single 2026 3 28929,
  .single 2038 3 84350]

def data : List Vector := [
  v6, v16, v17, v18, v19, v20, v21,
  v22, v23, v24, v1853, v2026, v2038]

theorem rows : Reads 2 3 .far (cols 2) (orders factors) data :=
  .cons row6 (.cons row16 (.cons row17 (.cons row18 (
  .cons row19 (.cons row20 (.cons row21 (.cons row22 (
  .cons row23 (.cons row24 (.cons row1853 (.cons row2026 (
  .cons row2038 (.nil)))))))))))))

theorem signs : good 2 .far factors = true := by decide +kernel

theorem balance : finish (orders factors) data = [(0,-115851/56)] := by decide +kernel

theorem excluded {u : Setup (3*3-1) 2 3} : ¬ Admissible u .far :=
  excludes (by decide) (by decide) rows signs balance (by decide +kernel)

#print axioms excluded

end At33

namespace At43

def factors : List Factor := [
  .single 6 1 0,
  .pair 16 77422125 (-154844250) 77422125,
  .pair 19 232266375 340657350 376787675,
  .pair 22 232266375 622473885 427370130,
  .single 1853 6 203806680,
  .single 2026 3 44072764,
  .single 2038 3 125703600]

def data : List Vector := [
  v6, v16, v17, v18, v19, v20, v21,
  v22, v23, v24, v1853, v2026, v2038]

theorem rows : Reads 3 3 .far (cols 3) (orders factors) data :=
  .cons row6 (.cons row16 (.cons row17 (.cons row18 (
  .cons row19 (.cons row20 (.cons row21 (.cons row22 (
  .cons row23 (.cons row24 (.cons row1853 (.cons row2026 (
  .cons row2038 (.nil)))))))))))))

theorem signs : good 3 .far factors = true := by decide +kernel

theorem balance : finish (orders factors) data = [(0,-86653700/33)] := by decide +kernel

theorem excluded {u : Setup (4*3-1) 3 3} : ¬ Admissible u .far :=
  excludes (by decide) (by decide) rows signs balance (by decide +kernel)

#print axioms excluded

end At43

namespace At53

def factors : List Factor := [
  .single 6 1 0,
  .pair 146 6541666560 (-11893939200) 5946969600,
  .pair 149 29437499520 58874999040 56942233920,
  .pair 152 29437499520 84419936640 63801522720,
  .single 1983 6 17054856000,
  .single 2156 3 4747402029,
  .single 2168 3 12539718100]

def data : List Vector := [
  v6, v146, v147, v148, v149, v150, v151,
  v152, v153, v154, v1983, v2156, v2168]

theorem rows : Reads 4 3 .far (cols 4) (orders factors) data :=
  .cons row6 (.cons row146 (.cons row147 (.cons row148 (
  .cons row149 (.cons row150 (.cons row151 (.cons row152 (
  .cons row153 (.cons row154 (.cons row1983 (.cons row2156 (
  .cons row2168 (.nil)))))))))))))

theorem signs : good 4 .far factors = true := by decide +kernel

theorem balance : finish (orders factors) data = [(0,-6968387061/91)] := by decide +kernel

theorem excluded {u : Setup (5*3-1) 4 3} : ¬ Admissible u .far :=
  excludes (by decide) (by decide) rows signs balance (by decide +kernel)

#print axioms excluded

end At53

namespace At63

def factors : List Factor := [
  .single 6 1 0,
  .pair 146 17344530 (-32211270) 16105635,
  .pair 149 104067180 256451265 241325973,
  .pair 152 104067180 332377830 265754520,
  .single 1983 6 48416940,
  .single 2156 3 15108408,
  .single 2168 3 39258100]

def data : List Vector := [
  v6, v146, v147, v148, v149, v150, v151,
  v152, v153, v154, v1983, v2156, v2168]

theorem rows : Reads 5 3 .far (cols 5) (orders factors) data :=
  .cons row6 (.cons row146 (.cons row147 (.cons row148 (
  .cons row149 (.cons row150 (.cons row151 (.cons row152 (
  .cons row153 (.cons row154 (.cons row1983 (.cons row2156 (
  .cons row2168 (.nil)))))))))))))

theorem signs : good 5 .far factors = true := by decide +kernel

theorem balance : finish (orders factors) data = [(0,-37011933/340)] := by decide +kernel

theorem excluded {u : Setup (6*3-1) 5 3} : ¬ Admissible u .far :=
  excludes (by decide) (by decide) rows signs balance (by decide +kernel)

#print axioms excluded

end At63

namespace At73

def factors : List Factor := [
  .single 6 1 0,
  .pair 146 352455792150 (-640828713000) 299053399400,
  .pair 149 2643418441125 6995713450250 6457875066125,
  .pair 152 2643418441125 8582527406250 7024594336125,
  .single 1983 6 981903249600,
  .single 2156 3 329937175612,
  .single 2168 3 846190672800]

def data : List Vector := [
  v6, v146, v147, v148, v149, v150, v151,
  v152, v153, v154, v1983, v2156, v2168]

theorem rows : Reads 6 3 .far (cols 6) (orders factors) data :=
  .cons row6 (.cons row146 (.cons row147 (.cons row148 (
  .cons row149 (.cons row150 (.cons row151 (.cons row152 (
  .cons row153 (.cons row154 (.cons row1983 (.cons row2156 (
  .cons row2168 (.nil)))))))))))))

theorem signs : good 6 .far factors = true := by decide +kernel

theorem balance : finish (orders factors) data = [(0,-2377352824/57)] := by decide +kernel

theorem excluded {u : Setup (7*3-1) 6 3} : ¬ Admissible u .far :=
  excludes (by decide) (by decide) rows signs balance (by decide +kernel)

#print axioms excluded

end At73

end Erdos1020.Pocket
