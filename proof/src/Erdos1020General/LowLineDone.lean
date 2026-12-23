import Erdos1020General.LowLineCut
import Erdos1020General.LowLineY4Row
import Erdos1020General.LowLineY5Row
import Erdos1020General.LowLineY6Row
import Erdos1020General.LowLineY7Row
import Erdos1020General.LowLineY8Row
import Erdos1020General.LowLineY9Row
import Erdos1020General.LowLineY10Row
import Erdos1020General.LowLineY11Row
import Erdos1020General.LowLineY12Row
import Erdos1020General.LowLineY13Row
import Erdos1020General.LowLineY14Row
import Erdos1020General.LowLineY15Row
import Erdos1020General.LowLineY16Row
import Erdos1020General.LowLineY17Row
import Erdos1020General.LowLineY18Row
import Erdos1020General.LowLineY19Row
import Erdos1020General.LowLineY20Row
import Erdos1020General.LowLineY21Row
import Erdos1020General.LowLineY22Row
import Erdos1020General.LowLineY23Row
import Erdos1020General.LowLineX3Column
import Erdos1020General.LowLineX4Column
import Erdos1020General.LowLineX5Column
import Erdos1020General.LowLineX6Column
import Erdos1020General.LowLineX7Column
import Erdos1020General.LowLineX8Column
import Erdos1020General.LowLineX9Column
import Erdos1020General.LowLineX10Column
import Erdos1020General.LowLineX11Column
import Erdos1020General.LowLineX12Column
import Erdos1020General.LowLineX13Column
import Erdos1020General.LowLineX14Column
import Erdos1020General.LowLineX15Column
import Erdos1020General.LowLineX16Column
import Erdos1020General.LowLineX17Column
import Erdos1020General.LowLineX18Column
import Erdos1020General.LowLineX19Column
import Erdos1020General.LowLineX20Column
import Erdos1020General.LowLineX21Column
import Erdos1020General.LowLineX22Column
import Erdos1020General.LowLineX23Column

/-! The finished lines of the low region as one cut of the issued queue.
Written by `notes/chord/smooth/cut.py`. -/

namespace Erdos1020.LowLine.LowLineDone
open Erdos1020.Domains Slice.Traces.Moments Dyad Stamp.Dispatch Stamp.Dispatch.Link
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

def ms : List ℕ := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def rs : List ℕ := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem rows : ∀ m ∈ ms, Row m := by
  simp only [ms,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  exact ⟨Y4.line,Y5.line,Y6.line,Y7.line,Y8.line,Y9.line,Y10.line,Y11.line,Y12.line,Y13.line,Y14.line,Y15.line,Y16.line,Y17.line,Y18.line,Y19.line,Y20.line,Y21.line,Y22.line,Y23.line⟩
theorem columns : ∀ r ∈ rs, Column r := by
  simp only [rs,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  exact ⟨X3.line,X4.line,X5.line,X6.line,X7.line,X8.line,X9.line,X10.line,X11.line,X12.line,X13.line,X14.line,X15.line,X16.line,X17.line,X18.line,X19.line,X20.line,X21.line,X22.line,X23.line⟩

/-- The pieces removed from the queue. -/
def out : Region → Spot → Bool := onLines ms rs
theorem empty : Empty out := lines_empty rows columns

/-- Original positions removed after the first forty of the pending list. -/
def slots : List ℕ := interval 48 50 ++ interval 223 235 ++ interval 280 653 ++ interval 3429 3594 ++ interval 3876 3952
theorem slots_size : slots.length = 628 := by decide +kernel
theorem slots_exact : (tailAt 40).filter (selected out) = slots := by decide +kernel

/-- Region, piece and digest of every removed position are those of the queue. -/
theorem listedY4 : Y4.pieces.all listed = true := by decide +kernel
theorem listedY5 : Y5.pieces.all listed = true := by decide +kernel
theorem listedY6 : Y6.pieces.all listed = true := by decide +kernel
theorem listedY7 : Y7.pieces.all listed = true := by decide +kernel
theorem listedY8 : Y8.pieces.all listed = true := by decide +kernel
theorem listedY9 : Y9.pieces.all listed = true := by decide +kernel
theorem listedY10 : Y10.pieces.all listed = true := by decide +kernel
theorem listedY11 : Y11.pieces.all listed = true := by decide +kernel
theorem listedY12 : Y12.pieces.all listed = true := by decide +kernel
theorem listedY13 : Y13.pieces.all listed = true := by decide +kernel
theorem listedY14 : Y14.pieces.all listed = true := by decide +kernel
theorem listedY15 : Y15.pieces.all listed = true := by decide +kernel
theorem listedY16 : Y16.pieces.all listed = true := by decide +kernel
theorem listedY17 : Y17.pieces.all listed = true := by decide +kernel
theorem listedY18 : Y18.pieces.all listed = true := by decide +kernel
theorem listedY19 : Y19.pieces.all listed = true := by decide +kernel
theorem listedY20 : Y20.pieces.all listed = true := by decide +kernel
theorem listedY21 : Y21.pieces.all listed = true := by decide +kernel
theorem listedY22 : Y22.pieces.all listed = true := by decide +kernel
theorem listedY23 : Y23.pieces.all listed = true := by decide +kernel
theorem listedX3 : X3.pieces.all listed = true := by decide +kernel
theorem listedX4 : X4.pieces.all listed = true := by decide +kernel
theorem listedX5 : X5.pieces.all listed = true := by decide +kernel
theorem listedX6 : X6.pieces.all listed = true := by decide +kernel
theorem listedX7 : X7.pieces.all listed = true := by decide +kernel
theorem listedX8 : X8.pieces.all listed = true := by decide +kernel
theorem listedX9 : X9.pieces.all listed = true := by decide +kernel
theorem listedX10 : X10.pieces.all listed = true := by decide +kernel
theorem listedX11 : X11.pieces.all listed = true := by decide +kernel
theorem listedX12 : X12.pieces.all listed = true := by decide +kernel
theorem listedX13 : X13.pieces.all listed = true := by decide +kernel
theorem listedX14 : X14.pieces.all listed = true := by decide +kernel
theorem listedX15 : X15.pieces.all listed = true := by decide +kernel
theorem listedX16 : X16.pieces.all listed = true := by decide +kernel
theorem listedX17 : X17.pieces.all listed = true := by decide +kernel
theorem listedX18 : X18.pieces.all listed = true := by decide +kernel
theorem listedX19 : X19.pieces.all listed = true := by decide +kernel
theorem listedX20 : X20.pieces.all listed = true := by decide +kernel
theorem listedX21 : X21.pieces.all listed = true := by decide +kernel
theorem listedX22 : X22.pieces.all listed = true := by decide +kernel
theorem listedX23 : X23.pieces.all listed = true := by decide +kernel
def positions : List ℕ := (Y4.pieces ++ Y5.pieces ++ Y6.pieces ++ Y7.pieces ++ Y8.pieces ++ Y9.pieces ++ Y10.pieces ++ Y11.pieces ++ Y12.pieces ++ Y13.pieces ++ Y14.pieces ++ Y15.pieces ++ Y16.pieces ++ Y17.pieces ++ Y18.pieces ++ Y19.pieces ++ Y20.pieces ++ Y21.pieces ++ Y22.pieces ++ Y23.pieces ++ X3.pieces ++ X4.pieces ++ X5.pieces ++ X6.pieces ++ X7.pieces ++ X8.pieces ++ X9.pieces ++ X10.pieces ++ X11.pieces ++ X12.pieces ++ X13.pieces ++ X14.pieces ++ X15.pieces ++ X16.pieces ++ X17.pieces ++ X18.pieces ++ X19.pieces ++ X20.pieces ++ X21.pieces ++ X22.pieces ++ X23.pieces).map Prod.fst
theorem listed_slots : positions.length = slots.length ∧ slots.all positions.contains = true ∧
    positions.all slots.contains = true := by decide +kernel

/-- The matching theorem without signs at the removed positions, for every `n`: neither the
first `n` pending signs nor the later ones include a removed position. -/
theorem after {l : Stamp.Atlas.Layouts} (n : ℕ) (a : Stamp.Atlas.Correct l) (c : Stamp.Credits.Proofs)
    (p : Prefix l 8) (q : Signed l issued three)
    (d : Signed l issued (without out (sliceAt 0 n)))
    (s : Signed l issued (without out (tailAt n))) : Slice.AnalyticInput :=
  without_after empty n a c p q d s

theorem left_after : (without out (tailAt 40)).length = 3748 := by
  have h := without_size out (tailAt 40)
  rw [slots_exact,slots_size,tail_size] at h
  omega

#print axioms empty
#print axioms slots_exact
#print axioms listed_slots
#print axioms after
#print axioms left_after
end Erdos1020.LowLine.LowLineDone
