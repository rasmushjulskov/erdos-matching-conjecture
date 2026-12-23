import Erdos1020General.StampAgreement

/-! Compact literals for a supplied layout and its row certificates.
The integers are interpreted without any string conversion. -/

namespace Erdos1020.Stamp.Print
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments
open Pocket.Fast (Batch Source Ticket)
variable {n k i : ℕ} {a : Wire.Area} {z : Region} {p : Palette}

def zig (n : ℕ) : ℤ := if n%2=0 then (n/2:ℕ) else -((n/2:ℕ):ℤ)

def term (n : ℕ) : Power × ℤ :=
  (⟨n % 32, (n >>> 5) % 32, (n >>> 10) % 8, (n >>> 13) % 8,
    (n >>> 16) % 8, (n >>> 19) % 8, (n >>> 22) % 8⟩,zig (n >>> 25))

def ticket (n : ℕ) : Ticket :=
  (n % 4096,(n >>> 12) % 8192,((n >>> 25 : ℕ) : ℤ))

def line (l : List ℕ) := l.map ticket

def fraction (l d : List ℕ) : Frac := ⟨l.map term,d⟩

def bunch (v : ℕ × List ℕ) : Bunch := ⟨v.1,v.2⟩

abbrev Columns := List (List Bunch)
def source (c : Columns) : Source := c.map (List.flatMap spread)

def palette (n : ℕ) (p : Palette) (i : ℕ) :=
  if i < n then p i else Frac.nat 0

def layout (n : ℕ) (p : Palette) (c : Columns) : Layout :=
  ⟨Array.ofFn fun i : Fin n => p i.val,c.toArray⟩

theorem price (n : ℕ) (p : Palette) (c : Columns) :
    palette n p = coefficient (layout n p c).palette := by
  funext j
  by_cases h : j < n
  · simp [palette,coefficient,layout,h]
  simp [palette,coefficient,layout,h]

theorem address (n : ℕ) (p : Palette) (c : Columns) :
    addresses (layout n p c) = source c := by simp [layout,addresses,source]

theorem finish {c : Columns} {b : ℕ}
    (h : Span a z (palette b p) (source c) 0 n k)
    (len : n = size a z) (count : k = (Pocket.Fast.unpack (source c)).length) :
    Aligned a z (layout b p c) := by
  rw [← address b p c] at h count
  exact h.aligned (price b p c) len count

#print axioms price
#print axioms finish
end Erdos1020.Stamp.Print
