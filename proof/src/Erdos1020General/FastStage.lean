import Erdos1020General.FastPiece

/-! Detach a long computation at a previously verified intermediate value. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

open Tape

/-- An arithmetic group can be checked with earlier groups supplied as data. -/
def overTape (a : Ops α) (s : Store α) : Script → Store α
  | [] => s
  | l::t =>
    let e := overTape a s t
    Tape.run a e l :: e

theorem following (a : Ops α) (u t : Script) :
    overTape a (build a t) u = build a (u++t) := by
  induction u with
  | nil => rfl
  | cons l u ih => rw [overTape,ih,List.cons_append,build]

def changeAt (x : α) : ℕ → List α → List α
  | _, [] => []
  | 0, _::t => x::t
  | j+1, y::t => y :: changeAt x j t

theorem same (l : List α) (e : α) (i : ℕ) :
    changeAt (l[i]?.getD e) i l = l := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change x :: changeAt (l[i]?.getD e) i l = _
      rw [ih]

def stageBlock (m r : ℕ) (z : Region) (n : ℕ) :=
  build (ops m r z) (fullScript.drop n)

def readStage (t : Store Maybe) (i : ℕ) :=
  ((t.headD [])[i]?).getD none

def plug (t : Store Maybe) (i : ℕ) (v : Maybe) :=
  match t with
  | [] => []
  | l::rest => changeAt v i l :: rest

theorem plug_id (t : Store Maybe) (i : ℕ) :
    plug t i (readStage t i) = t := by
  cases t with
  | nil => rfl
  | cons l t => exact congrArg (· :: t) (same l none i)

def resumeAt (m r : ℕ) (z : Region) (n d j : ℕ) (v : Maybe) :=
  overTape (ops m r z) (plug (stageBlock m r z (n+d)) j v) ((fullScript.drop n).take d)

theorem substitute (n d : ℕ) {v : Maybe} (h : readStage (stageBlock m r z (n+d)) j = v) :
    stageBlock m r z n = resumeAt m r z n d j v := by
  rw [resumeAt,← h,plug_id,stageBlock,stageBlock,← List.drop_drop,following,List.take_append_drop]

def rebuild (m r : ℕ) (z : Region) (e : Store Maybe) :=
  let a := ops m r z
  Tape.run a e eqRowsOut ++ Tape.run a e baseRowsOut ++
    (if marked z then Tape.run a e traceRowsOut else []) ++ supplement a (col m z) m r z ++
    Tape.run a e baseDataOut ++ (if marked z then Tape.run a e traceDataOut else [])

theorem final_rows {v : Maybe} (h : readStage (stageBlock m r z 0) j = v) :
    rows m r z = rebuild m r z (plug (stageBlock m r z 0) j v) := by
  rw [← h,plug_id,stageBlock,List.drop_zero]
  rfl

#print axioms following
#print axioms same
#print axioms plug_id
#print axioms substitute
#print axioms final_rows
end Erdos1020.Pocket.Fast
