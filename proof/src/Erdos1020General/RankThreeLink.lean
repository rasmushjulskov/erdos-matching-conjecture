import Erdos1020General.RankThreeTotal
import Erdos1020General.RankThreeBlocks
import Erdos1020General.StampSaved
import Erdos1020General.DyadRoster
import Erdos1020General.CertScores
import Erdos1020General.SymbolWeights

/-! Connect the integer tables of the low region with the frozen layout,
gates, block sizes and coordinate bounds of the existing sign statement. -/

open Finset
namespace Erdos1020.RankThree
open Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad Erdos1020.Domains
set_option Elab.async false
set_option maxRecDepth 100000

variable {m : ℕ}

theorem number_eq (m : ℕ) (p : P) : P.eval (target (exactInputs m 3)) p = number m p := rfl

theorem fraction_eq (m : ℕ) (D : Bank) (c : Frac) :
    Frac.eval (target (exactInputs m 3)) D c = fraction m D c := rfl

theorem Low.gate_table : every (fun j => Nat.beq (gateTop j) 0 ||
    gateOk (reversed Gate.bank) gateTop gateBottom j) 0 60 = true := by decide +kernel

theorem Low.gates : Gates (reversed Gate.bank) gateTop gateBottom := by
  intro j hj ne
  have h := every_at gate_table hj
  simp only [Bool.or_eq_true] at h
  exact h.resolve_left fun e => ne (Nat.eq_of_beq_eq_true e)

theorem Low.coefficient_eq {i : ℕ} (h : i < 1105) :
    coefficient Stamp.Archive.Low.layout.palette i = fetch i := by
  simp only [Stamp.Archive.Low.layout,Stamp.Archive.Low.numer,restoreLinear,
    Slice.SignWitness.Replay.vec_map,Slice.SignWitness.Replay.vec_zip,coefficient,
    Slice.SignWitness.Replay.vec_get]
  rw [Slice.SignWitness.Replay.get,ite_eq_left h]
  simp only [fetch,Stamp.Archive.unpack,powerAt,Slice.SignWitness.Replay.vec_get]

theorem Low.value (hm : 4 ≤ m) : ∀ i < 1105, coefs i ≠ 0 →
    Frac.eval (target (exactInputs m 3)) (reversed Gate.bank)
        (coefficient Stamp.Archive.Low.layout.palette i) * real ((m:ℝ)-4) 128 28 common =
      signed ((m:ℝ)-4) 128 (2^127) 28 (coefs i) := by
  intro i hi ne
  rw [coefficient_eq hi,fraction_eq]
  exact coef hm gates (every_at fractions hi) ne

theorem weighted_part (y f : ℕ → ℝ) : ∀ n i k : ℕ,
    (((Slice.SignWitness.Replay.part i n f).zipIdx k).map fun x => y x.2 * x.1).sum =
      ∑ j ∈ range n, y (k+j) * f (i+j)
  | 0,_,_ => by simp [Slice.SignWitness.Replay.part]
  | n+1,i,k => by
    rw [Slice.SignWitness.Replay.part_cons,List.zipIdx_cons,List.map_cons,List.sum_cons,
      weighted_part y f n (i+1) (k+1),sum_range_succ',add_comm]
    simp only [Nat.add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by
      rw [show k+1+j = k+(j+1) by omega,show i+1+j = i+(j+1) by omega]

/-- The weighted score of the frozen layout is the sum over its columns. -/
theorem Low.scores (m : ℕ) (s : ℝ) (y : ℕ → ℝ) :
    weighted y (gathered (target (exactInputs m 3)) (reversed Gate.bank)
      Stamp.Archive.Low.layout (weight s weights)) =
    ∑ j ∈ range 602, y j * column weights s (fun i => Frac.eval (target (exactInputs m 3))
      (reversed Gate.bank) (coefficient Stamp.Archive.Low.layout.palette i))
        (Stamp.Archive.Low.cols j) := by
  have e : gathered (target (exactInputs m 3)) (reversed Gate.bank) Stamp.Archive.Low.layout
      (weight s weights) = Slice.SignWitness.Replay.part 0 602 fun j =>
        column weights s (fun i => Frac.eval (target (exactInputs m 3)) (reversed Gate.bank)
          (coefficient Stamp.Archive.Low.layout.palette i)) (Stamp.Archive.Low.cols j) := by
    rw [gathered,show Stamp.Archive.Low.layout.cols =
      Slice.SignWitness.Replay.vec 602 Stamp.Archive.Low.cols from rfl,
      Slice.SignWitness.Replay.vec_list,Slice.SignWitness.Replay.part,
      Slice.SignWitness.Replay.part,List.map_map]
    rfl
  rw [e,weighted]
  have := weighted_part y (fun j => column weights s (fun i => Frac.eval
    (target (exactInputs m 3)) (reversed Gate.bank)
      (coefficient Stamp.Archive.Low.layout.palette i)) (Stamp.Archive.Low.cols j)) 602 0 0
  simpa only [Nat.zero_add] using this

theorem Low.walk_ok : walk weights dim 6 (shapes 5 .low) = true := by decide +kernel

theorem Low.shapes_eq (hm : 4 ≤ m) : shapes (m+1) .low = shapes 5 .low := by
  simp only [shapes,singles,ite_eq_right (show ¬ m+1 ≤ 4 by omega)]
  rfl

theorem Low.height_eq (hm : 4 ≤ m) : height (m+1) .low = 2192 := by
  simp only [height,ite_eq_right (show ¬ m+1 ≤ 4 by omega)]
  rfl

theorem Low.weight_out (s : ℝ) {i : ℕ} (h : 2192 ≤ i) : weight s weights i = 0 := by
  apply weight_blank
  rw [weights,ite_eq_right (by omega)]
  decide +kernel

theorem Low.read (hm : 4 ≤ m) (s : ℝ) :
    readAt (fun i : Fin (height (m+1) .low) => weight s weights i.val) = weight s weights := by
  funext i
  unfold readAt
  split
  · rfl
  · exact (weight_out s (by have := height_eq hm; omega)).symm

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

theorem Low.caps_grid : below cap (fees ((sample .grid).1+1) (sample .grid).2 .low) 0 = true := by
  decide +kernel
theorem Low.caps_x : below cap (fees ((sample .x).1+1) (sample .x).2 .low) 0 = true := by
  decide +kernel

theorem Low.cap_ok (hm : 4 ≤ m) (j : ℕ) :
    Score.get (costs (Wire.area m 3) .low) j ≤ cap j := by
  by_cases h : 24 ≤ m
  · rw [show Wire.area m 3 = .x by simp [Wire.area,h,show ¬ m ≤ 3 by omega]]
    simpa only [costs,Nat.zero_add] using below_get caps_x j
  · rw [show Wire.area m 3 = .grid by simp [Wire.area,h,show ¬ m ≤ 3 by omega]]
    simpa only [costs,Nat.zero_add] using below_get caps_grid j

theorem Low.cap_small (j : ℕ) : cap j ≤ 4096 :=
  (Nat.mod_lt _ (by norm_num [Nat.shiftLeft_eq])).le

#print axioms Low.value
#print axioms Low.scores
#print axioms Low.walk_ok
#print axioms Low.cap_ok
end Erdos1020.RankThree
