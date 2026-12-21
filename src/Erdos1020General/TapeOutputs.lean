import Erdos1020General.TapeOut14

/-! Join the checked segments of the two lower triangles. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

theorem run_append {α : Type} (a : Ops α) (e : Store α) (l t : List Step) :
    run a e (l ++ t) = run a e l ++ run a e t := List.map_append

def baseDataOut : List Step :=
  basePiece0Out ++
  basePiece8Out ++
  basePiece9Out ++
  basePiece10Out ++
  basePiece11Out ++
  basePiece12Out ++
  basePiece13Out ++
  basePiece14Out ++
  basePiece15Out ++
  basePiece16Out ++
  basePiece17Out ++
  basePiece23Out

theorem baseDataOut_ok : run syntaxOps syntaxTable baseDataOut =
    baseData.map unroll := by
  simp only [baseDataOut,baseData,List.map_append,run_append,
    basePiece0Out_ok,
    basePiece8Out_ok,
    basePiece9Out_ok,
    basePiece10Out_ok,
    basePiece11Out_ok,
    basePiece12Out_ok,
    basePiece13Out_ok,
    basePiece14Out_ok,
    basePiece15Out_ok,
    basePiece16Out_ok,
    basePiece17Out_ok,
    basePiece23Out_ok]

def traceDataOut : List Step :=
  tracePiece0Out ++
  tracePiece23Out ++
  tracePiece25Out ++
  tracePiece27Out ++
  tracePiece29Out ++
  tracePiece31Out ++
  tracePiece33Out ++
  tracePiece34Out ++
  tracePiece35Out ++
  tracePiece37Out ++
  tracePiece39Out ++
  tracePiece41Out ++
  tracePiece42Out ++
  tracePiece43Out ++
  tracePiece44Out ++
  tracePiece45Out ++
  tracePiece50Out ++
  tracePiece58Out ++
  tracePiece66Out

theorem traceDataOut_ok : run syntaxOps syntaxTable traceDataOut =
    traceData.map unroll := by
  simp only [traceDataOut,traceData,List.map_append,run_append,
    tracePiece0Out_ok,
    tracePiece23Out_ok,
    tracePiece25Out_ok,
    tracePiece27Out_ok,
    tracePiece29Out_ok,
    tracePiece31Out_ok,
    tracePiece33Out_ok,
    tracePiece34Out_ok,
    tracePiece35Out_ok,
    tracePiece37Out_ok,
    tracePiece39Out_ok,
    tracePiece41Out_ok,
    tracePiece42Out_ok,
    tracePiece43Out_ok,
    tracePiece44Out_ok,
    tracePiece45Out_ok,
    tracePiece50Out_ok,
    tracePiece58Out_ok,
    tracePiece66Out_ok]

#print axioms baseDataOut_ok
#print axioms traceDataOut_ok
end Erdos1020.Slice.Traces.Moments.Code.Tape
