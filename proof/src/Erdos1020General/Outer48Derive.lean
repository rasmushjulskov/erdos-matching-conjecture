import Erdos1020General.OuterDerive
import Erdos1020General.Outer48Goal
import Erdos1020General.Outer48Complete

/-! Use the reduction to a finite mark experiment at every rank from 3 onward. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From48
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem reduce (f : Finish) : Goal := by
  intro n m r M T G H hm p o ls lt g l u lo hi
  let e := T.orderEmbOfFin rfl
  have im : univ.map e.toEmbedding = T := map_orderEmbOfFin_univ _ _
  have v := report_budget hm p o g l u lo
  obtain ⟨z,done⟩ := f _ v hi
  exact done _ (Outer.derive p o g ls lt im (lt_trans (by norm_num) lo) z)

#print axioms reduce
end Erdos1020.Slice.Traces.Outer.Test.From48
