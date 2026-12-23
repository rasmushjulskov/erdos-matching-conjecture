import Erdos1020General.OuterRead

/-! The reduction to a finite mark experiment uses just the two induction hypotheses in the exterior theorem. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {q : ℕ} {e : Fin q ↪o Fin n}

theorem derive (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1)) (im : univ.map e.toEmbedding = T)
    (u : 0 < mass m r G H T) (z : 0 < delta m r M T G H T) :
    Observed m r (report m r M T G H) (observe m r M T G H e.toEmbedding) := by
  let d := e.toEmbedding
  let a := pull d (markMean m r M T G H)
  let F := fun i => pull d (atMark m r M T G H i)
  let v := report m r M T G H
  have h := shape_image p im
  have hr := p.hr
  have hn := h.room
  have pf : Probability r (pull d (ind G)) := fun _ _ => ind_range _ _
  have x := get_net p im z
  have zero := labels_sum r v.Q a
  refine ⟨h,z,mark_ne p,zero,mark_zero (a := a) (F := F) (mark_ne p) (fun _ => rfl) _ _ _,
    order_image p o.toPair lt im z,successes p o.toPair ls im z,
    parents_range (by omega) pf,?_,parents_ip (by omega) (by omega) _ _,x.1,x.2.1,x.2.2,?_,
    get_signal p o g ls im u z,?_⟩
  · exact (parents_mean (by omega) (by omega) _).trans (mean_pull im _ _)
  · change avg M (fun i => mean (r-1) (residualAt m r v.shiftCost v.Q a F i)) = v.shiftCost
    simp only [residual_mean h,avg_const (mark_ne p)]
  intro γ pg a0
  have l : mass m r G H T ≤ mean r (pull d (ind G)) := by
    rw [mean_pull (show univ.map d = T from im),gain_mean (by have := p.room;omega)]
    linarith only [mul_le_mul_of_nonneg_left (p.lower_mean o.toPair)
      (lower_pos (by have := p.hm;omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le]
  exact boost h pf zero u l pg (by rw [mean_pull (show univ.map d = T from im)]; exact a0)

theorem reduce (f : Finish) : Goal := by
  intro n m r M T G H hm p o ls lt g l u lo hi
  let e := T.orderEmbOfFin rfl
  have im : univ.map e.toEmbedding = T := map_orderEmbOfFin_univ _ _
  have v := report_budget hm p o g l u lo hi
  obtain ⟨z,done⟩ := f _ v
  exact done _ (derive p o g ls lt im (lt_trans (by norm_num) lo) z)

#print axioms derive
#print axioms reduce
end Erdos1020.Slice.Traces.Outer
