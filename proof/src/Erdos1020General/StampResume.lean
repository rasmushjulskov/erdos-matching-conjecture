import Erdos1020General.StampCache
import Erdos1020General.FastStage

/-! Detach a symbolic sum at a literal value checked against its previous
checkpoint. A proof of this equality is needed to take any such step. -/

namespace Erdos1020.Stamp.Cache
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (overTape following changeAt)
open Tape

noncomputable section
variable {w : Frame} {n i d : ℕ} {a : Wire.Area} {z : Region} {v : Image}

def stage (w : Frame) (a : Wire.Area) (z : Region) (n : ℕ) :=
  build (arithmetic w a z) (fullScript.drop n)

def atHead (t : Store (Result w)) (i : ℕ) :=
  ((t.headD [])[i]?).getD none

def patch (t : Store (Result w)) (i : ℕ) (v : Result w) :=
  match t with
  | [] => []
  | l::rest => changeAt v i l :: rest

theorem patch_id (t : Store (Result w)) (i : ℕ) :
    patch t i (atHead t i) = t := by
  cases t with
  | nil => rfl
  | cons l t => exact congrArg (· :: t) (Pocket.Fast.same l none i)

abbrev Claim (w : Frame) (a : Wire.Area) (z : Region) (n i : ℕ) (v : Image) :=
  report (atHead (stage w a z n) i) = some v

def pinned (e : Claim w a z n i v) :=
  patch (stage w a z n) i (saved v _ e)

theorem pinned_eq (e : Claim w a z n i v) : pinned e = stage w a z n := by
  rw [pinned,saved_ok v _ e,patch_id]

theorem resume (n d : ℕ) (e : Claim w a z (n+d) i v) :
    stage w a z n =
    overTape (arithmetic w a z) (pinned e) ((fullScript.drop n).take d) := by
  rw [pinned_eq,stage,stage,← List.drop_drop,following,List.take_append_drop]

def rebuild (w : Frame) (a : Wire.Area) (z : Region) (t : Store (Result w)) :=
  let b := arithmetic w a z
  let m := (sample a).1
  let r := (sample a).2
  Tape.run b t eqRowsOut ++ Tape.run b t baseRowsOut ++
    (if marked z then Tape.run b t traceRowsOut else []) ++
    supplement b (column w (m+1) z) m r z ++
    Tape.run b t baseDataOut ++ (if marked z then Tape.run b t traceDataOut else [])

theorem final_rows (e : Claim w a z 0 i v) :
    table w (sample a).1 (sample a).2 z = rebuild w a z (pinned e) := by
  rw [pinned_eq,stage,List.drop_zero,table,sample_eq]
  rfl

end

#print axioms pinned_eq
#print axioms resume
#print axioms final_rows
end Erdos1020.Stamp.Cache
