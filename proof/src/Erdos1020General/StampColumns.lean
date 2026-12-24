import Erdos1020General.StampRows

/-! Address a coefficient by its column offset and index in the supplied
palette. The mass argument proves an exact permutation, with no hashing. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Ticket Batch Source)
variable {m r i j n k b d : ℕ} {a : Wire.Area} {w : Frame} {z : Region} {s : Point}
  {l u : Batch} {p : Palette} {A : Source}

def spread (b : Bunch) : List (ℕ × ℤ) := b.rows.map (fun i => (i,(b.id:ℤ)))

def addresses (t : Layout) : Source := t.cols.toList.map (List.flatMap spread)

def applyCell (p : Palette) (u : Pocket.Fast.Cell) : Cell :=
  (u.1,u.2.1,p u.2.2.toNat)

theorem flatten_rows (p : Palette) (l : Batch) :
    flatten (rows p l) = (Pocket.Fast.flatAt 0 l).map (applyCell p) := by
  unfold flatten rows Pocket.Fast.flatAt
  rw [List.zipIdx_map,List.flatMap_map,List.map_flatMap]
  simp only [Function.comp_def,Prod.map,id,List.map_map,applyCell,atTicket]

theorem spread_ok (t : Layout) :
    (Pocket.Fast.unpack (addresses t)).map (applyCell (coefficient t.palette)) =
      restore t := by
  unfold addresses Pocket.Fast.unpack restore
  rw [List.zipIdx_map,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => List.flatMap f t.cols.toList.zipIdx)
  funext x
  rcases x with ⟨l,j⟩
  simp only [Function.comp_def,Prod.map,id,List.map_map,List.map_flatMap,spread,
    applyCell,Int.toNat_natCast]
  rfl

theorem permutation {t : Layout} (q : p = coefficient t.palette)
    (e : Pocket.Fast.fits (addresses t) 0 l = true)
    (count : Pocket.Fast.mass l = (Pocket.Fast.unpack (addresses t)).length) :
    (flatten (rows p l)).Perm (restore t) := by
  rw [flatten_rows,← spread_ok t,← q]
  exact (Pocket.Fast.permutation e count).map _

theorem Reads.join (h : Reads a z p i l) (g : Reads a z p j u)
    (e : i+l.length = j) : Reads a z p i (l++u) := by
  subst j
  intro m r hm hr t f
  simp only [List.length_append,List.take_add,List.drop_drop,h hm hr t f,g hm hr t f,
    rows,List.map_append]

def Span (a : Wire.Area) (z : Region) (p : Palette) (A : Source) (i n k : ℕ) : Prop :=
  ∃ l : Batch, Reads a z p i l ∧ Pocket.Fast.fits A i l = true ∧
    l.length = n ∧ Pocket.Fast.mass l = k

theorem Span.piece (c : check w a z p i l = true) (h : Pocket.Fast.fits A i l = true)
    (len : l.length = n) (count : Pocket.Fast.mass l = k) : Span a z p A i n k :=
  ⟨l,check_ok c,h,len,count⟩

theorem Span.join (h : Span a z p A i n k) (f : Span a z p A j d b)
    (e : i+n = j) : Span a z p A i (n+d) (k+b) := by
  obtain ⟨l,rl,hl,rfl,rfl⟩ := h
  obtain ⟨u,ru,hu,rfl,rfl⟩ := f
  exact ⟨l++u,rl.join ru e,Pocket.Fast.fits_join hl hu e,List.length_append,
    by simp [Pocket.Fast.mass]⟩

end Erdos1020.Stamp
