import Erdos1020General.StampSection
import Erdos1020General.StampLiteral

/-! Row entries can be ported to a different column order, palette, and
parameter range by checking the word number and coefficient address. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Batch Ticket)
variable {a b : Wire.Area} {z v : Region} {s : Point} {f : Key → ℝ} {i j k n m r d : ℕ}
    {l u : Batch} {p q : Palette} {α β : ℕ → ℕ}

namespace Common

abbrev Cell := Option ℕ × ℕ

def atCell (a : Wire.Area) (z : Region) (α : ℕ → ℕ) (u : Ticket) : Cell :=
  ((sequence ((sample a).1+1) z)[u.1]?, α u.2.2.toNat)

def keys (a : Wire.Area) (z : Region) (α : ℕ → ℕ) (l : Batch) :=
  l.map (List.map (atCell a z α))

def Matches (a : Wire.Area) (z : Region) (α : ℕ → ℕ) (l : Batch)
    (b : Wire.Area) (v : Region) (β : ℕ → ℕ) (u : Batch) :=
  (keys a z α l == keys b v β u) = true

noncomputable def readCell (D : Palette) (s : Point) (f : Key → ℝ) (x : Cell) :=
  evalWord f ((x.1.map letters).getD []) * Frac.eval s.flip (reversed Gate.bank) (D x.2)

theorem read_keys (a : Wire.Area) (z : Region) (D : Palette) (α : ℕ → ℕ)
    (s : Point) (f : Key → ℝ) (l : Batch) :
    rates a z (D ∘ α) s f l =
    (keys a z α l).map (fun c => (c.map (readCell D s f)).sum) := by
  simp only [rates,rows,keys,List.map_map,Function.comp_def,score,costAt,coordinate,
    atTicket,readCell,atCell,← at_decode,wordAt,products,List.getElem?_map,evalWord,decode]

theorem Matches.values (h : Matches a z α l b v β u)
    {D : Palette} (hp : p = D ∘ α) (hq : q = D ∘ β) (s : Point) (f : Key → ℝ) :
    rates a z p s f l = rates b v q s f u := by
  rw [hp,hq,read_keys,read_keys,eq_of_beq h]

theorem Matches.join {l' u' : Batch} (h : Matches a z α l b v β u)
    (g : Matches a z α l' b v β u') :
    Matches a z α (l ++ l') b v β (u ++ u') := by
  rw [Matches,beq_iff_eq] at *
  simp only [keys,List.map_append] at *
  rw [h,g]

theorem Matches.length (h : Matches a z α l b v β u) : l.length = u.length := by
  simpa only [keys,List.length_map] using congrArg List.length (eq_of_beq h)

end Common

open Common
noncomputable section

def part (i n : ℕ) (l : Batch) := (l.drop i).take n

theorem RowsAt.partOf (h : RowsAt a z p k d l) (i n : ℕ) (ok : i+n ≤ d) :
    RowsAt a z p (k+i) n (part i n l) := by
  refine ⟨ProofAt.take (ProofAt.drop h.1 i) n,?_⟩
  rw [part,List.length_take,List.length_drop,h.2,min_eq_left (by omega)]

theorem RowsAt.move (h : RowsAt a z p i n l) (e : EqualPart a z i b v j n)
    (t : Matches a z α l b v β u) {D : Palette} (hp : p = D ∘ α) (hq : q = D ∘ β) :
    RowsAt b v q j n u := by
  have len := t.length.symm.trans h.2
  refine ⟨?_,len⟩
  intro m r hm hr f
  have g := h.1 hm hr f
  rw [h.2,e,t.values hp hq] at g
  rw [len]
  exact g

theorem RowsAt.whole {t : Layout} (h : RowsAt a z p 0 n l)
    (ok : Pocket.Fast.fits (addresses t) 0 l = true)
    (hp : p = coefficient t.palette)
    (hlen : n = size a z)
    (mass : Pocket.Fast.mass l = (Pocket.Fast.unpack (addresses t)).length) :
    Aligned a z t := by
  intro m r hm hr eq w f
  have b : (program m r z f).length = l.length := by
    rw [← actual_virtual,eq,← (virtual_ok hm hr a bulk z f).length_eq,h.2,hlen]
    rfl
  have row := ProofAt.actual_rows h.1 hm hr eq f
  rw [List.drop_zero,List.take_of_length_le b.le] at row
  rw [row,target_eq hm hr,← by_row,← by_column]
  exact ((permutation hp ok mass).map _).sum_eq

theorem RowsAt.finish {c : Print.Columns} (h : RowsAt a z (Print.palette k p) 0 n l)
    (ok : Pocket.Fast.fits (Print.source c) 0 l = true)
    (hlen : n = size a z)
    (mass : Pocket.Fast.mass l = (Pocket.Fast.unpack (Print.source c)).length) :
    Aligned a z (Print.layout k p c) := by
  rw [← Print.address k p c] at ok mass
  exact h.whole ok (Print.price k p c) hlen mass

end

#print axioms Common.read_keys
#print axioms Common.Matches.join
#print axioms RowsAt.partOf
#print axioms RowsAt.move
#print axioms RowsAt.finish
end Erdos1020.Stamp
