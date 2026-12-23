import Erdos1020General.StampLedger
import Erdos1020General.SignWitnessDyadIndex

/-! Access the word number of a ticket by its column.
The indexed test agrees with lookup in the entire word list. -/

namespace Erdos1020.Stamp.Index
open Erdos1020.Domains Symbolic Slice.Traces.Moments
open Pocket.Fast (Batch Ticket)
variable {α : Type} {a b : Wire.Area} {z w : Region}
    {l t : Batch} {q r : ℕ → ℕ}

structure Book (α : Type) where
  size : ℕ
  cell : ℕ → α

def Book.list (s : Book α) := Slice.SignWitness.Replay.part 0 s.size s.cell

def Book.get (s : Book α) (j : ℕ) := if j < s.size then some (s.cell j) else none

theorem Book.at_pos (s : Book α) (j : ℕ) : s.list[j]? = s.get j := by
  unfold list Slice.SignWitness.Replay.part
  rw [← List.range_eq_range', List.getElem?_map]
  by_cases h : j < s.size
  · simp [get,h]
  rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
  simp [get,h]

abbrev Codes := Book ℕ

def word (s : Codes) (q : ℕ → ℕ) (u : Ticket) : Common.Cell :=
  (s.get u.1, q u.2.2.toNat)

def rows (s : Codes) (q : ℕ → ℕ) (l : Batch) := l.map (List.map (word s q))

def texts (s : Codes) (a : Wire.Area) (z : Region) :=
  s.list = sequence ((sample a).1+1) z

theorem lookup {s : Codes} (h : texts s a z) (q : ℕ → ℕ) :
    Common.atCell a z q = word s q := by
  funext u
  unfold Common.atCell word
  rw [← show _ = _ from h,Book.at_pos]

theorem same {s d : Codes} (h : texts s a z) (g : texts d b w)
    (e : (rows s q l == rows d r t) = true) :
    Common.Matches a z q l b w r t := by
  unfold Common.Matches Common.keys
  rw [lookup h,lookup g]
  exact e

#print axioms Book.at_pos
#print axioms same
end Erdos1020.Stamp.Index
