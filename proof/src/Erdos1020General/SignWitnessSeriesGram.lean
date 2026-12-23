import Erdos1020General.SignWitnessSeriesBytes

/-! Connect all decoded polynomial coefficients to the exact Gram rows
of Hints.weights, including off-diagonal doubling. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad

theorem lower_eq (w : Weights) (n i : ℕ) :
    Hints.lower (vec (n*n) (fun j => w (i+j))) n n =
      lower (get (n*n) (fun j => w (i+j)) Packed.zero) n := by
  have h (x : ℕ) :
      Hints.weight (vec (n*n) (fun j => w (i+j))) n x =
      gramRow (get (n*n) (fun j => w (i+j)) Packed.zero) n x := by
    funext y
    simp only [Hints.weight,Hints.dot,Hints.read,vec_get,gramRow,productSum]
  simp only [Hints.lower,lower,h]

def tiles (w : Weights) (i : ℕ) : List ℕ → List Packed
  | [] => []
  | n::ds => lower (get (n*n) (fun j => w (i+j)) Packed.zero) n ++ tiles w (i+n*n) ds

theorem tiles_append (w : Weights) (i : ℕ) (ds es : List ℕ) :
    tiles w i (ds ++ es) = tiles w i ds ++ tiles w (i+area ds) es := by
  induction ds generalizing i with
  | nil => simp [tiles,area]
  | cons n ds ih =>
    rw [List.cons_append,tiles,tiles,ih,List.append_assoc]
    simp [area,add_assoc]

variable {ds : List ℕ} {w v : Weights} {i j k t n m l p q r s u a d : ℕ}
    {raw : Stream} {ps : Keys}

theorem groups_eq (ratio : ℕ) (h : filled s d ps (get n raw 0) w k ds = true) :
    Hints.blocks s d ds (Binary.blocks (data ratio n raw) ps (k*ps.length) ds) =
      tiles w k ds := by
  induction ds generalizing k with
  | nil => rfl
  | cons b ds ih =>
    rw [filled,Bool.and_eq_true] at h
    rw [Binary.blocks,Hints.blocks,List.headD_cons,List.tail_cons,← Nat.add_mul,ih h.2,tiles]
    rw [show ((List.range (b*b)).toArray.map
        (fun i => Binary.row (data ratio n raw) ps (k*ps.length+i) (b*b) 56)).map
        (Hints.digit s d) = vec (b*b) (fun i => w (k+i)) from square ratio h.1,lower_eq]

def slice (ds : List ℕ) (w v : Weights) (i n k j t : ℕ) :=
  decide (tiles w k ((ds.drop i).take n) = part j t v)

theorem connect (h : slice ds w v i n k j t = true)
    (e : slice ds w v l m p q r = true)
    (step : i+n = l) (words : k + area ((ds.drop i).take n) = p)
    (rows : j+t = q) (count : n+m = s) (total : t+r = u) :
    slice ds w v i s k j u = true := by
  subst l p q s u
  simp only [slice,decide_eq_true_eq] at h e ⊢
  rw [List.take_add,List.drop_drop,tiles_append,h,e,part_add]

theorem weights_eq {spot : Spot} {ratio : ℕ}
    (scale : ratio < 256)
    (keys : ps = Binary.positions ratio spot.grid.step spot.factors)
    (six : every (freeOK spot.grid.step spot.factors ps (get n raw 0) w) 0 6 = true)
    (mat : filled spot.grid.step spot.factors ps (get n raw 0) w 6 ds = true)
    (h : slice ds w v 0 m 6 6 t = true) (cover : ds.length ≤ m)
    (size : 6+t = a) (free : part 0 6 w = part 0 6 v) :
    (Binary.hints spot ds (data ratio n raw)).weights spot.grid.step spot.factors ds = vec a v := by
  subst a
  simp only [slice,decide_eq_true_eq,List.drop_zero,List.take_of_length_le cover] at h
  apply Array.toList_inj.mp
  rw [vec_list,part_add,Nat.zero_add]
  have first := free_eq ratio six
  unfold vec at first
  simp only [Binary.hints,byte_zero scale,← keys,Hints.weights,List.toList_toArray,
    groups_eq ratio mat,h,first,free]

#print axioms groups_eq
#print axioms connect
#print axioms weights_eq
end Erdos1020.Slice.SignWitness.Replay.Series
