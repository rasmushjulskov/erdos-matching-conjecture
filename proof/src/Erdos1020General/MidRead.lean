import Erdos1020General.MidSignal

/-! The sampled experiment satisfies the stronger correlation bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {n m r q l : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

/-- The correlation bound may subtract any proved part of the linear energy. -/
def Sharp (m r : ℕ) (v : Report) (b : Experiment l n) : Prop :=
  ∀ {A B D : ℝ}, 0 ≤ A → 0 ≤ B →
    v.E-omegaR m r*v.Q^2*b.V r ≤ A^2 →
    (D ≤ 0 ∨ 0 < b.V r ∧ D*b.V r ≤ R r*b.Y^2) → v.u*(1-v.u)-D ≤ B^2 →
    omegaR m r*(v.Q-v.bar)*v.u ≤ R r*v.Q*b.Y+xParam m*v.unit m r+
      xParam m/omegaR m r*(A+xParam m*(xi m r/2))*B

theorem get_sharp (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    (ls : LSStatement m r) {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = T)
    (u : 0 < mass m r G H T) (z : 0 < delta m r M T G H T) :
    Sharp m r (report m r M T G H) (observe m r M T G H e.toEmbedding) := by
  intro A B D ha hb eA eD eB
  have h := shape_image p im
  have l := left_energy h z M (pull e.toEmbedding (markMean m r M T G H))
    (fun i => pull e.toEmbedding (atMark m r M T G H i))
  rw [image_energy p im] at l
  have y : Probability r (pull e.toEmbedding (ind G)) := fun _ _ => ind_range _ _
  have f := rest_cap (B := B) h y (labels_sum r _ _) eD (by rw [mean_pull im]; exact eB)
  have j := sharp_signal h z ha hb (xi_pos p.hm p.hr).le
    ((mean_pull im r _).trans (delta_mean p G H)) (l.trans eA) f
    (fun _ hy => (ranges p o.toPair (image_row im hy)).2) (image_test p o.toPair ls im)
    (image_correction p o g im u)
  rw [mean_pull im] at j
  exact j

#print axioms get_sharp
end Erdos1020.Slice.Traces.Outer.Test.Mid
