import Erdos1020General.FastBag

/-! Read the common sparse array by columns or by rows. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

noncomputable section
open Certificate

def rate (D i : ℕ) (u : ℕ × ℤ) := if i = u.1 then (u.2:ℝ)/D else 0
def entry (D i : ℕ) (c : List (ℕ × ℤ)) := (c.map (rate D i)).sum
def get (D i : ℕ) (a : Source) (j : ℕ) := entry D i (a[j]?.getD [])
def array (D : ℕ) (a : Source) (m : ℕ) (z : Region) : ArrayAt m z :=
  fun i j => get D i.val a j.val

def price (w : ℕ → ℝ) (D i : ℕ) (x : Cell) :=
  w x.2.1 * (if i = x.1 then (x.2.2:ℝ)/D else 0)

def dotAt (w : ℕ → ℝ) (D : ℕ) (l : List Ticket) :=
  (l.map fun u => w u.1 * ((u.2.2:ℝ)/D)).sum

variable (w : ℕ → ℝ) (D : ℕ) (a : Source)

theorem by_columns (i : ℕ) :
    ((unpack a).map (price w D i)).sum =
      ∑ j ∈ Finset.range a.length, w j * get D i a j := by
  have t : Align (get D i a) 0 (a.map (entry D i)) := by
    intro j q h
    rw [List.getElem?_map] at h
    obtain ⟨col,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [get,hc]
  have e := Dyad.subtotal_range w _ _ 0 t
  simp only [List.length_map,Nat.zero_add] at e
  rw [← e,Dyad.subtotal,List.zipIdx_map,List.map_map,unpack]
  apply distribute
  rintro ⟨c,j⟩
  simp only [Function.comp_apply,Prod.map,id,List.map_map,entry]
  exact outside c (w j) (fun _ => rfl)

theorem by_rows (l : Batch) (i o : ℕ) :
    ((flatAt o l).map (price w D i)).sum =
      if i < o then 0 else dotAt w D (l[i-o]?.getD []) := by
  induction l generalizing o with
  | nil => simp [flatAt,dotAt]
  | cons c l ih =>
    rw [flatAt,List.zipIdx_cons,List.flatMap_cons,List.map_append,List.sum_append]
    change _ + ((flatAt (o+1) l).map (price w D i)).sum = _
    rw [ih,List.map_map]
    simp only [Function.comp_def,price]
    by_cases h : i = o
    · subst o; simp [dotAt]
    by_cases b : i < o
    · have b' : i < o+1 := by omega
      simp [h,b,b']
    have b' : ¬ i < o+1 := by omega
    have e : i-o = (i-(o+1))+1 := by omega
    simp [h,b,b',e]

theorem formula (f : Key → ℝ) (l : List Ticket) :
    evaluate f (l.map fun u => (sorted (wordAt (m+1) z u.1), (u.2.2:ℚ)/D)) =
      dotAt (coordinate m z f) D l := by
  simp only [evaluate,val,List.map_map,dotAt,Function.comp_def,eval_sorted,coordinate,
    ← at_decode,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  simp [decode,evalWord,Function.comp_def]

theorem score {l : Batch} (h : fits a 0 l = true)
    (e : mass l = (unpack a).length) (b : a.length = width z)
    (i : Fin (height (m+1) z)) :
    scores (array D a m z) (fun j => w j.val) i =
      dotAt w D (l[i.val]?.getD []) := by
  have eq := ((permutation h e).map (price w D i.val)).sum_eq
  rw [by_rows,by_columns,b,← Fin.sum_univ_eq_sum_range] at eq
  simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero] at eq
  rw [eq,scores]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

#print axioms by_columns
#print axioms by_rows
#print axioms formula
#print axioms score
end Erdos1020.Pocket.Fast
