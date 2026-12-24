import Erdos1020General.SignWitnessDyadSign
import Erdos1020General.SignWitnessDyadPeak

/-! The exact real array determined by the layout. Column groups can
contain repeated row indices. Missing indices contribute zero. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Symbolic Erdos1020.Domains
open Traces.Moments Certificate

variable {m r n j : ℕ} {z : Region} {l : Layout}

def multiplicity (xs : List ℕ) (i : ℕ) : ℝ :=
  (xs.map fun x => if i = x then (1:ℝ) else 0).sum

theorem row_sum (w : Fin n → ℝ) (xs : List ℕ) :
    (xs.map (readAt w)).sum = ∑ i, w i * multiplicity xs i.val := by
  induction xs with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    have e := single n x (readAt w) 1
    simp only [readAt.fin,mul_one] at e
    unfold multiplicity at *
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,e]
    by_cases h : x < n <;> simp [h,readAt]

def cell (s : Point) (D : Bank) (p : Array Frac) (bs : List Bunch) (i : ℕ) : ℝ :=
  (bs.map fun b => multiplicity b.rows i * Frac.eval s D (coefficient p b.id)).sum

theorem cell_eq (s : Point) (D : Bank) (p : Array Frac) (bs : List Bunch)
    (w : Fin n → ℝ) :
    (bs.map (Erdos1020.Symbolic.charge s D p (readAt w))).sum =
      ∑ i, w i * cell s D p bs i.val := by
  induction bs with
  | nil => simp [cell]
  | cons b bs ih =>
    unfold cell at *
    simp only [List.map_cons,List.sum_cons,ih,mul_add,sum_add_distrib]
    rw [Erdos1020.Symbolic.charge,row_sum,sum_mul]
    simp only [mul_assoc]

def layoutArray (m r : ℕ) (z : Region) (l : Layout) : ArrayAt m z :=
  fun i j => cell (Erdos1020.Symbolic.target (Parameters.exactInputs m r))
    (reversed Gate.bank) l.palette (l.cols.toList[j.val]?.getD []) i.val

theorem gather_eq (w : Fin (height (m+1) z) → ℝ) (j : Fin (width z)) :
    ((gathered (Erdos1020.Symbolic.target (Parameters.exactInputs m r))
      (reversed Gate.bank) l (readAt w))[j.val]?).getD 0 =
      ∑ i, w i * layoutArray m r z l i j := by
  simp only [gathered,List.getElem?_map,layoutArray]
  cases e : l.cols.toList[j.val]? with
  | none => simp [cell]
  | some bs => exact cell_eq _ _ _ bs w

theorem weighted_fin (a : List ℝ) (size : a.length = n) (y : Fin n → ℝ) :
    weighted (readAt y) a = ∑ j : Fin n, y j * (a[j.val]?.getD 0) := by
  have align : Align (fun i => a[i]?.getD 0) 0 a := by
    intro i x e
    simp [e]
  change Erdos1020.Dyad.subtotal (readAt y) 0 a = _
  rw [subtotal_range _ _ _ _ align,size,← Fin.sum_univ_eq_sum_range]
  simp only [Nat.zero_add,readAt.fin]

theorem array_sum (cols : l.cols.size = width z) (w : Fin (height (m+1) z) → ℝ)
    (y : Fin (width z) → ℝ) :
    weighted (readAt y) (gathered (Erdos1020.Symbolic.target (Parameters.exactInputs m r))
      (reversed Gate.bank) l (readAt w)) =
      value w (layoutArray m r z l) y := by
  rw [weighted_fin _ (by simp only [gathered,List.length_map,Array.length_toList,cols])]
  simp only [gather_eq,value,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

#print axioms row_sum
#print axioms cell_eq
#print axioms array_sum
end Erdos1020.Slice.SignWitness.Replay
