import Erdos1020General.LowLineFourColumns
import Erdos1020General.LowLineLink
import Erdos1020General.StampSavedLink
import Erdos1020General.StampFourLowSavedLink

/-! The layout at the matching parameter three has its own columns and multiplier
bounds, but each of its coefficients is a coefficient of the grid layout. So the
tables of a line stay the same, and only the columns are matched here. -/

open Finset
namespace Erdos1020.LowLine.Four
open Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad Erdos1020.Domains
open Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def columns (j : ℕ) : List Bunch := bunches (columnSize j) (columnWord j)

/-- The same bunch, with the position of its coefficient in the grid layout. -/
def moved (b : Bunch) : Bunch := ⟨Stamp.FourLow.route b.id-1,b.rows⟩
def routed (b : Bunch) : Bool := Nat.blt b.id 1100 &&
  (Nat.blt 0 (Stamp.FourLow.route b.id) && Nat.ble (Stamp.FourLow.route b.id) 1105)

noncomputable def columnOk (j : ℕ) : Bool :=
  sameBunch (columns j) ((Stamp.Archive.FromFourLow.cols j).map moved) &&
    (Stamp.Archive.FromFourLow.cols j).all routed

theorem columns0 : every columnOk 0 43 = true := by decide +kernel
theorem columns1 : every columnOk 43 43 = true := by decide +kernel
theorem columns2 : every columnOk 86 43 = true := by decide +kernel
theorem columns3 : every columnOk 129 43 = true := by decide +kernel
theorem columns4 : every columnOk 172 43 = true := by decide +kernel
theorem columns5 : every columnOk 215 43 = true := by decide +kernel
theorem columns6 : every columnOk 258 43 = true := by decide +kernel
theorem columns7 : every columnOk 301 43 = true := by decide +kernel
theorem columns8 : every columnOk 344 43 = true := by decide +kernel
theorem columns9 : every columnOk 387 43 = true := by decide +kernel
theorem columns10 : every columnOk 430 43 = true := by decide +kernel
theorem columns11 : every columnOk 473 43 = true := by decide +kernel
theorem columns12 : every columnOk 516 43 = true := by decide +kernel
theorem columns13 : every columnOk 559 43 = true := by decide +kernel

theorem columns_ok : every columnOk 0 602 = true :=
  (together (together (together columns0 (together columns1 columns2 rfl rfl) rfl rfl) (together (together columns3 columns4 rfl rfl) (together columns5 columns6 rfl rfl) rfl rfl) rfl rfl) (together (together columns7 (together columns8 columns9 rfl rfl) rfl rfl) (together (together columns10 columns11 rfl rfl) (together columns12 columns13 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem columns_eq {j : ℕ} (h : j < 602) :
    columns j = (Stamp.Archive.FromFourLow.cols j).map moved ∧
      ∀ b ∈ Stamp.Archive.FromFourLow.cols j, routed b = true := by
  have := every_at columns_ok h
  rw [columnOk,Bool.and_eq_true] at this
  exact ⟨sameBunch_ok this.1,List.all_eq_true.mp this.2⟩

theorem coefficient_eq {b : Bunch} (h : routed b = true) :
    coefficient Stamp.Archive.FromFourLow.layout.palette b.id =
      coefficient Stamp.Archive.Low.layout.palette (moved b).id := by
  simp only [routed,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  obtain ⟨h1,h2,h3⟩ := h
  rw [Stamp.Archive.FromFourLow.link,Stamp.Archive.Low.link,Stamp.FourLow.t,Stamp.GridLow.t,
    ← Stamp.Print.price,← Stamp.Print.price]
  have a : Stamp.FourLow.route b.id-1 < 1105 := by omega
  simp only [Stamp.Print.palette,moved,h1,a,ite_true,Stamp.FourLow.fetch,Function.comp_apply,
    Stamp.FourLow.bank,Stamp.extend,h2.ne',h3,ite_false]

/-- The weighted score of the frozen layout is the sum over its columns. -/
theorem scores (S : Sheet) (pt : Point) (s : ℝ) (y : ℕ → ℝ) :
    weighted y (gathered pt (reversed Gate.bank) Stamp.Archive.FromFourLow.layout (S.weight s)) =
    ∑ j ∈ range 602, y j * S.column s (fun i => Frac.eval pt (reversed Gate.bank)
      (coefficient Stamp.Archive.Low.layout.palette i)) (columns j) := by
  have e : gathered pt (reversed Gate.bank) Stamp.Archive.FromFourLow.layout (S.weight s) =
      part 0 602 fun j => S.column s (fun i => Frac.eval pt (reversed Gate.bank)
          (coefficient Stamp.Archive.FromFourLow.layout.palette i))
        (Stamp.Archive.FromFourLow.cols j) := by
    rw [gathered,show Stamp.Archive.FromFourLow.layout.cols =
        vec 602 Stamp.Archive.FromFourLow.cols from rfl,vec_list,part,part,List.map_map]
    rfl
  rw [e,weighted]
  have := weighted_part y (fun j => S.column s (fun i => Frac.eval pt (reversed Gate.bank)
      (coefficient Stamp.Archive.FromFourLow.layout.palette i))
    (Stamp.Archive.FromFourLow.cols j)) 602 0 0
  simp only [Nat.zero_add] at this
  rw [this]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨c,r⟩ := columns_eq (mem_range.mp hj)
  rw [c]
  congr 1
  simp only [Sheet.column,List.map_map]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  simp only [Function.comp_apply]
  rw [coefficient_eq (r b hb)]
  rfl

theorem height_eq : height (3+1) .low = 2062 := by decide +kernel

theorem read (S : Sheet) (h : ∀ i, 2062 ≤ i → S.W i = S.Q.bias) (s : ℝ) :
    readAt (fun i : Fin (height (3+1) .low) => S.weight s i.val) = S.weight s := by
  funext i
  unfold readAt
  split
  · rfl
  · rw [Sheet.weight,h i (by have := height_eq; omega),Load.value,sub_self]

theorem area_eq (r : ℕ) : Wire.area 3 r = .four := rfl

theorem caps : below cap (fees ((sample .four).1+1) (sample .four).2 .low) 0 = true := by
  decide +kernel

theorem cap_ok (r j : ℕ) : Score.get (costs (Wire.area 3 r) .low) j ≤ cap j := by
  rw [area_eq]
  simpa only [costs,Nat.zero_add] using below_get caps j

#print axioms columns_eq
#print axioms coefficient_eq
#print axioms scores
#print axioms read
#print axioms cap_ok
end Erdos1020.LowLine.Four
