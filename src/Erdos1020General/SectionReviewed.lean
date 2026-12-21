import Erdos1020General.SectionFar
import Erdos1020General.SectionCells04
import Erdos1020General.SectionCells05
import Erdos1020General.SectionCells06
import Erdos1020General.SectionCells07
import Erdos1020General.SectionCells08
import Erdos1020General.SectionCells09
import Erdos1020General.SectionCells10
import Erdos1020General.SectionCells11
import Erdos1020General.SectionCells12
import Erdos1020General.SectionCells13
import Erdos1020General.SectionCells14
import Erdos1020General.SectionCells15

/-! The far-region theorem on the reviewed ranges. All scalar inputs are
computed here in the kernel. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Ranks

theorem reviewed : Table := by
  intro k r hr s
  rcases s with ⟨rfl,p⟩ | ⟨rfl,p⟩ | ⟨rfl,p⟩ | ⟨rfl,p⟩ | h
  · exact row4 r hr ⟨hr,Or.inr p⟩
  · exact row5 r hr ⟨hr,Or.inr p⟩
  · exact row6 r hr ⟨hr,Or.inr p⟩
  · exact row7 r hr ⟨hr,Or.inr p⟩
  · have c : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row8 r hr ⟨hr,Or.inl rfl⟩
    · exact row9 r hr ⟨hr,Or.inl rfl⟩
    · exact row10 r hr ⟨hr,Or.inl rfl⟩
    · exact row11 r hr ⟨hr,Or.inl rfl⟩
    · exact row12 r hr ⟨hr,Or.inl rfl⟩
    · exact row13 r hr ⟨hr,Or.inl rfl⟩
    · exact row14 r hr ⟨hr,Or.inl rfl⟩
    · exact row15 r hr ⟨hr,Or.inl rfl⟩

open Traces Traces.Moments

theorem far_reviewed {n k r : ℕ} (hk : Reviewed k r) {u : Setup n k r} :
    ¬ Admissible u .far := by
  intro o
  have h : n = (k+1)*r-1 := o.frame.ground
  subst n
  exact table_exclusion reviewed o.frame.hr hk o

#print axioms reviewed
#print axioms far_reviewed
end Erdos1020.Slice.Ordered.Sections
