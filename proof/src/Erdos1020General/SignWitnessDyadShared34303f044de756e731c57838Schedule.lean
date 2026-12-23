import Erdos1020General.SignWitnessDyadShared34303f044de756e731c57838Routes

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

namespace Erdos1020.Slice.SignWitness.Replay.S34303f044
open Erdos1020.Dyad Erdos1020.Symbolic

theorem denominators : restoreLinear denom = reversed Gate.bank := by
  apply Array.toList_inj.mp
  simp only [denom,restoreLinear,reversed,Gate.bank,Array.toList_map,vec_list,
    powerAt,vec_get]
  simp only [Gate.choices,List.map_cons,List.map_nil,Gate.fullCut,Gate.productCut,
    Gate.tailCut,Gate.u,Gate.up,Gate.am,Gate.tm,Gate.tj,Gate.mb,Gate.mB,
    Gate.mbt,Gate.mBt,Gate.add,Gate.mul,Gate.diff,P.mul,P.plus,AddRules.sum,
    Rules.product]
  decide +kernel

theorem schedule : Compiles (reversed Gate.bank) layout.palette code :=
  packed_valid (fs := numerRows) (p := numer.powers) (den := denom)
    (ac := aSeq) (bc := bSeq) (cc := cSeq) (divs := divs)
    aTrace bTrace cTrace denominators

#print axioms denominators
#print axioms schedule
end Erdos1020.Slice.SignWitness.Replay.S34303f044
