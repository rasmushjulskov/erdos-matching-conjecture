import Erdos1020General.SignWitnessDyadBytes

/-! Prove the exact packed products of the decoded square matrices by
joining sublists of complete blocks. The verifier retains both the signed
product and the sum of absolute contributions before cancellation. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad

abbrev Weights := ℕ → Packed

theorem scalar_digit (z : ℤ) : Hints.digit 1 0 (mono z) = Packed.scalar z := by
  by_cases h : z = 0
  · subst z; rfl
  simp [Hints.digit,mono,h,degree,Packed.fromDigits,code,size,Packed.scalar]

def productSum (v : Weights) (n i j : ℕ) :=
  (List.range n).foldr (fun k a => ((v (i*n+k)).mul (v (j*n+k))).add a) Packed.zero

def gramRow (v : Weights) (n i j : ℕ) :=
  let q := productSum v n i j
  if j < i then q.times 2 else q

def lower (v : Weights) (n : ℕ) :=
  (List.range n).flatMap fun i => (List.range (i+1)).map (gramRow v n i)

theorem lower_eq (w : Words) (n i : ℕ) :
    Hints.lower ((vec (n*n) (fun j => mono (w (i+j)))).map (Hints.digit 1 0)) n n =
      lower (get (n*n) (fun j => Packed.scalar (w (i+j))) Packed.zero) n := by
  have h (x : ℕ) :
      Hints.weight (vec (n*n) (fun j => Packed.scalar (w (i+j)))) n x =
      gramRow (get (n*n) (fun j => Packed.scalar (w (i+j))) Packed.zero) n x := by
    funext y
    simp only [Hints.weight,Hints.dot,Hints.read,vec_get,gramRow,productSum]
  simp only [vec_map,scalar_digit,Hints.lower,lower,h]

def triangles (w : Words) (i : ℕ) : List ℕ → List Packed
  | [] => []
  | n::ds =>
    lower (get (n*n) (fun j => Packed.scalar (w (i+j))) Packed.zero) n ++
      triangles w (i+n*n) ds

theorem gram_eq (w : Words) (i : ℕ) (ds : List ℕ) :
    Hints.blocks 1 0 ds (matrices w i ds) = triangles w i ds := by
  induction ds generalizing i with
  | nil => rfl
  | cons n ds ih =>
    simp only [matrices,Hints.blocks,List.headD_cons,List.tail_cons,triangles,ih,lower_eq]

theorem triangles_append (w : Words) (i : ℕ) (ds es : List ℕ) :
    triangles w i (ds ++ es) = triangles w i ds ++ triangles w (i+area ds) es := by
  induction ds generalizing i with
  | nil => simp [triangles,area]
  | cons n ds ih =>
    rw [List.cons_append,triangles,triangles,ih,List.append_assoc]
    simp [area,add_assoc]

def slice (ds : List ℕ) (w : Words) (v : Weights) (i n k j t : ℕ) :=
  decide (triangles w k ((ds.drop i).take n) = part j t v)

variable {ds : List ℕ} {w : Words} {v : Weights} {i j k t n m l p q r s u a : ℕ}

theorem connect (h : slice ds w v i n k j t = true)
    (e : slice ds w v l m p q r = true)
    (step : i+n = l) (words : k + area ((ds.drop i).take n) = p)
    (rows : j+t = q) (count : n+m = s) (total : t+r = u) :
    slice ds w v i s k j u = true := by
  subst l p q s u
  simp only [slice,decide_eq_true_eq] at h e ⊢
  rw [List.take_add,List.drop_drop,triangles_append,h,e,part_add]

theorem free_eq (w : Words) :
    (List.range 6).map (fun i =>
      Hints.digit 1 0 (((vec 6 (fun j => mono (w j)))[i]?).getD [])) =
      part 0 6 (fun i => Packed.scalar (w i)) := by
  rw [part,← List.range_eq_range']
  apply List.map_congr_left
  intro i hi
  rw [vec_get,get,ite_eq_left (List.mem_range.mp hi),scalar_digit]

theorem weights_eq (h : slice ds w v 0 n 6 6 t = true) (cover : ds.length ≤ n)
    (size : 6+t = a) (free : part 0 6 (fun i => Packed.scalar (w i)) = part 0 6 v) :
    (proposal ds w).weights 1 0 ds = vec a v := by
  subst a
  simp only [slice,decide_eq_true_eq,List.drop_zero,List.take_of_length_le cover] at h
  apply Array.toList_inj.mp
  rw [vec_list,part_add,Nat.zero_add]
  simp only [Hints.weights,proposal,List.toList_toArray,gram_eq,h,free_eq,free]

#print axioms scalar_digit
#print axioms gram_eq
#print axioms connect
#print axioms weights_eq
end Erdos1020.Slice.SignWitness.Replay
