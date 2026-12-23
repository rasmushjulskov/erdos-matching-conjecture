import Erdos1020General.StampCuts

/-! Count the remaining numerical pieces for each conditional input.
These identities do not assert that any analytic cutoff holds. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Dyad
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000

def total (c : Chart) := (zones.flatMap (pieces c)).length

theorem baseLow : (pieces (uniform 384) .low).length = 1150 := by decide +kernel

theorem baseMiddle : (pieces (uniform 384) .middle).length = 896 := by decide +kernel

theorem baseFar : (pieces (uniform 384) .far).length = 918 := by decide +kernel

theorem baseSmall : (pieces (uniform 384) .small).length = 710 := by decide +kernel

theorem baseMedium : (pieces (uniform 384) .medium).length = 974 := by decide +kernel

theorem baseLarge : (pieces (uniform 384) .large).length = 804 := by decide +kernel

theorem baseTotal : total (uniform 384) = 5452 := by
  simp only [total,zones,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,baseLow,baseMiddle,baseFar,
    baseSmall,baseMedium,baseLarge]

theorem localLow : (pieces paper .low).length = 1117 := by decide +kernel

theorem localMiddle : (pieces paper .middle).length = 888 := by decide +kernel

theorem localFar : (pieces paper .far).length = 910 := by decide +kernel

theorem localSmall : (pieces paper .small).length = 580 := by decide +kernel

theorem localMedium : (pieces paper .medium).length = 939 := by decide +kernel

theorem localLarge : (pieces paper .large).length = 804 := by decide +kernel

theorem localTotal : total paper = 5238 := by
  simp only [total,zones,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,localLow,localMiddle,localFar,
    localSmall,localMedium,localLarge]

theorem sixteenLow : (pieces far16 .low).length = 1117 := localLow

theorem sixteenMiddle : (pieces far16 .middle).length = 888 := localMiddle

theorem sixteenFar : (pieces far16 .far).length = 475 := by decide +kernel

theorem sixteenSmall : (pieces far16 .small).length = 580 := localSmall

theorem sixteenMedium : (pieces far16 .medium).length = 939 := localMedium

theorem sixteenLarge : (pieces far16 .large).length = 804 := localLarge

theorem sixteenTotal : total far16 = 4803 := by
  simp only [total,zones,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,sixteenLow,sixteenMiddle,sixteenFar,
    sixteenSmall,sixteenMedium,sixteenLarge]

theorem eightLow : (pieces far8 .low).length = 1117 := localLow

theorem eightMiddle : (pieces far8 .middle).length = 888 := localMiddle

theorem eightFar : (pieces far8 .far).length = 262 := by decide +kernel

theorem eightSmall : (pieces far8 .small).length = 580 := localSmall

theorem eightMedium : (pieces far8 .medium).length = 939 := localMedium

theorem eightLarge : (pieces far8 .large).length = 804 := localLarge

theorem eightTotal : total far8 = 4590 := by
  simp only [total,zones,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,eightLow,eightMiddle,eightFar,
    eightSmall,eightMedium,eightLarge]

theorem lastLow : (pieces sections .low).length = 1117 := localLow

theorem lastMiddle : (pieces sections .middle).length = 888 := localMiddle

theorem lastFar : (pieces sections .far).length = 220 := by decide +kernel

theorem lastSmall : (pieces sections .small).length = 580 := localSmall

theorem lastMedium : (pieces sections .medium).length = 939 := localMedium

theorem lastLarge : (pieces sections .large).length = 804 := localLarge

theorem lastTotal : total sections = 4548 := by
  simp only [total,zones,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,lastLow,lastMiddle,lastFar,
    lastSmall,lastMedium,lastLarge]

#print axioms baseTotal
#print axioms localTotal
#print axioms sixteenTotal
#print axioms eightTotal
#print axioms lastTotal
end Erdos1020.Stamp.Trim
