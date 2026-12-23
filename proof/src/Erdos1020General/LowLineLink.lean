import Erdos1020General.LowLineAgree
import Erdos1020General.LowLineUnpack
import Erdos1020General.LowLineScore
import Erdos1020General.LowLineGram
import Erdos1020General.DyadRoster
import Erdos1020General.CertScores
import Erdos1020General.SymbolWeights

/-! Connect the columns, block sizes and multiplier bounds of the lines with the
frozen layout of the low region. -/

open Finset
namespace Erdos1020.LowLine
open Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad Erdos1020.Domains
open Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

variable {m r : ℕ} {s : ℝ}

theorem weighted_part (y f : ℕ → ℝ) : ∀ n i k : ℕ,
    (((part i n f).zipIdx k).map fun x => y x.2 * x.1).sum = ∑ j ∈ range n, y (k+j) * f (i+j)
  | 0,_,_ => by simp [part]
  | n+1,i,k => by
    rw [part_cons,List.zipIdx_cons,List.map_cons,List.sum_cons,
      weighted_part y f n (i+1) (k+1),sum_range_succ',add_comm]
    simp only [Nat.add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by
      rw [show k+1+j = k+(j+1) by omega,show i+1+j = i+(j+1) by omega]

/-- The weighted score of the frozen layout is the sum over its columns. -/
theorem scores (S : Sheet) (pt : Point) (s : ℝ) (y : ℕ → ℝ) :
    weighted y (gathered pt (reversed Gate.bank) Stamp.Archive.Low.layout (S.weight s)) =
    ∑ j ∈ range 602, y j * S.column s (fun i => Frac.eval pt (reversed Gate.bank)
      (coefficient Stamp.Archive.Low.layout.palette i)) (columns j) := by
  have e : gathered pt (reversed Gate.bank) Stamp.Archive.Low.layout (S.weight s) =
      part 0 602 fun j => S.column s (fun i => Frac.eval pt (reversed Gate.bank)
          (coefficient Stamp.Archive.Low.layout.palette i)) (Stamp.Archive.Low.cols j) := by
    rw [gathered,show Stamp.Archive.Low.layout.cols = vec 602 Stamp.Archive.Low.cols from rfl,
      vec_list,part,part,List.map_map]
    rfl
  rw [e,weighted]
  have := weighted_part y (fun j => S.column s (fun i => Frac.eval pt (reversed Gate.bank)
      (coefficient Stamp.Archive.Low.layout.palette i)) (Stamp.Archive.Low.cols j)) 602 0 0
  simp only [Nat.zero_add] at this
  rw [this]
  exact sum_congr rfl fun j hj => by rw [columns_eq (mem_range.mp hj)]

theorem shapes_eq (hm : 4 ≤ m) : shapes (m+1) .low = shapes 5 .low := by
  simp only [shapes,singles,ite_eq_right (show ¬ m+1 ≤ 4 by omega)]
  rfl

theorem height_eq (hm : 4 ≤ m) : height (m+1) .low = 2192 := by
  simp only [height,ite_eq_right (show ¬ m+1 ≤ 4 by omega)]
  rfl

theorem read (hm : 4 ≤ m) (S : Sheet) (h : ∀ i, 2192 ≤ i → S.W i = S.Q.bias) (s : ℝ) :
    readAt (fun i : Fin (height (m+1) .low) => S.weight s i.val) = S.weight s := by
  funext i
  unfold readAt
  split
  · rfl
  · rw [Sheet.weight,h i (by have := height_eq hm; omega),Load.value,sub_self]

/-- Compare a list with the packed bounds in one pass. -/
def below (cap : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | x::xs,i => Nat.ble x (cap i) && below cap xs (i+1)

theorem below_get {cap : ℕ → ℕ} : ∀ {l : List ℕ} {i : ℕ}, below cap l i = true →
    ∀ j, Score.get l.toArray j ≤ cap (i+j)
  | [],_,_,_ => by simp [Score.get]
  | x::xs,i,h,j => by
    simp only [below,Bool.and_eq_true] at h
    cases j with
    | zero => simpa [Score.get] using Nat.le_of_ble_eq_true h.1
    | succ j =>
      have := below_get h.2 j
      rw [show i+(j+1) = i+1+j by omega]
      simpa [Score.get] using this

theorem caps_grid : below cap (fees ((sample .grid).1+1) (sample .grid).2 .low) 0 = true := by
  decide +kernel
theorem caps_x : below cap (fees ((sample .x).1+1) (sample .x).2 .low) 0 = true := by decide +kernel
theorem caps_y : below cap (fees ((sample .y).1+1) (sample .y).2 .low) 0 = true := by decide +kernel

theorem cap_ok (hm : 4 ≤ m) (h : ¬ (24 ≤ m ∧ 24 ≤ r)) (j : ℕ) :
    Score.get (costs (Wire.area m r) .low) j ≤ cap j := by
  have m3 : ¬ m ≤ 3 := by omega
  by_cases a : 24 ≤ m
  · rw [show Wire.area m r = .x by simp [Wire.area,a,m3,show ¬ 24 ≤ r from fun b => h ⟨a,b⟩]]
    simpa only [costs,Nat.zero_add] using below_get caps_x j
  · by_cases b : 24 ≤ r
    · rw [show Wire.area m r = .y by simp [Wire.area,a,b,m3]]
      simpa only [costs,Nat.zero_add] using below_get caps_y j
    · rw [show Wire.area m r = .grid by simp [Wire.area,a,b,m3]]
      simpa only [costs,Nat.zero_add] using below_get caps_grid j

#print axioms columns_eq
#print axioms scores
#print axioms read
#print axioms cap_ok
end Erdos1020.LowLine
