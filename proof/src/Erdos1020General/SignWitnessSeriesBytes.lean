import Erdos1020General.SignWitnessSeriesWords

/-! Decode polynomial hints directly from the original bytes. Free rows
are contiguous. A matrix entry has one coefficient in each successive
square plane. Blocks can be checked independently and reassembled. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad

abbrev Keys := List Binary.Index

def coeffs (a : Stream) (ps : Keys) (k n b : ℕ) : Digits :=
  ps.zipIdx.filterMap fun (p,i) =>
    let v := integer a (k+n*i) p.x b p.scale
    if v = 0 then none else some (p.key,v)

theorem row_eq (ratio n : ℕ) (f : Stream) (ps : Keys) (k t b : ℕ) :
    Binary.row (data ratio n f) ps k t b = coeffs (get n f 0) ps k t b := by
  simp only [Binary.row,coeffs,integer_eq]

/-- The expected values include the uncontracted norm and the signed code. -/
def cell (s d : ℕ) (ps : Keys) (a : Stream) (w : Weights) (k t j : ℕ) :=
  decide (Hints.digit s d (coeffs a ps (k*ps.length+j) t 56) = w (k+j))

def filled (s d : ℕ) (ps : Keys) (a : Stream) (w : Weights) (k : ℕ) :
    List ℕ → Bool
  | [] => true
  | n::ds => every (cell s d ps a w k (n*n)) 0 (n*n) &&
      filled s d ps a w (k+n*n) ds

theorem filled_append (s d : ℕ) (ps : Keys) (a : Stream) (w : Weights)
    (k : ℕ) (ds es : List ℕ) :
    filled s d ps a w k (ds ++ es) =
      (filled s d ps a w k ds && filled s d ps a w (k+area ds) es) := by
  induction ds generalizing k with
  | nil => simp [filled,area]
  | cons n ds ih =>
    rw [List.cons_append,filled,filled,ih,Bool.and_assoc]
    simp [area,add_assoc]

def sectionOK (ds : List ℕ) (s d : ℕ) (ps : Keys) (a : Stream) (w : Weights)
    (i n k : ℕ) :=
  filled s d ps a w k ((ds.drop i).take n)

variable {s d i j n m k l u : ℕ} {ds : List ℕ} {ps : Keys} {a : Stream} {w : Weights}

theorem single {b : ℕ} (shape : (ds.drop i).take 1 = [b])
    (h : every (cell s d ps a w k (b*b)) 0 (b*b) = true) :
    sectionOK ds s d ps a w i 1 k = true := by
  rw [sectionOK,shape,filled]
  exact Bool.and_eq_true_iff.mpr ⟨h,rfl⟩

theorem extend (left : sectionOK ds s d ps a w i n k = true)
    (right : sectionOK ds s d ps a w j m l = true)
    (step : i+n = j) (words : k + area ((ds.drop i).take n) = l) (count : n+m = u) :
    sectionOK ds s d ps a w i u k = true := by
  subst j l u
  unfold sectionOK at left right ⊢
  rw [List.take_add,List.drop_drop,filled_append,left,right,Bool.and_self]

theorem finish (h : sectionOK ds s d ps a w 0 n 6 = true) (cover : ds.length ≤ n) :
    filled s d ps a w 6 ds = true := by
  simpa only [sectionOK,List.drop_zero,List.take_of_length_le cover] using h

def freeOK (s d : ℕ) (ps : Keys) (a : Stream) (w : Weights) (i : ℕ) :=
  decide (Hints.digit s d (coeffs a ps (i*ps.length) 1 112) = w i)

theorem free_eq {raw : Stream} (ratio : ℕ)
    (h : every (freeOK s d ps (get n raw 0) w) 0 6 = true) :
    (List.range 6).map (fun i => Hints.digit s d
      (((vec 6 (fun j => Binary.row (data ratio n raw) ps (j*ps.length) 1 112))[i]?).getD [])) =
      part 0 6 w := by
  rw [part,← List.range_eq_range']
  apply List.map_congr_left
  intro i hi
  rw [vec_get,get,ite_eq_left (List.mem_range.mp hi),row_eq]
  exact of_decide_eq_true (every_at h (List.mem_range.mp hi))

theorem square {raw : Stream} (ratio : ℕ)
    (e : every (cell s d ps (get n raw 0) w k m) 0 m = true) :
    (vec m (fun i => Binary.row (data ratio n raw) ps (k*ps.length+i) m 56)).map
      (Hints.digit s d) = vec m (fun i => w (k+i)) := by
  rw [vec_map]
  apply vectors
  intro i hi
  rw [row_eq]
  exact of_decide_eq_true (every_at e hi)

#print axioms extend
#print axioms finish
#print axioms free_eq
#print axioms square
end Erdos1020.Slice.SignWitness.Replay.Series
