import Erdos1020General.RankTrial

/-! Eliminate all conditional expectations. Only scalar estimates remain in the comparison. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def debt (z : Design ℝ) (n m r : ℕ) (e h v D₀ : ℝ) :=
  let b := lowWeight (m+1) r
  let l := inclusion m r
  let a := z.origin l
  let k := z.lip l
  let x := xParam m
  a*(b*v+squarePrice x (lo r (n-r)) b D₀ + x*missCost z.d m r h v z.w.u z.w.j) +
    lipCost x l k D₀ + diffCost m r n k z.w.a z.w.b - net m r e h v D₀ a k

theorem Trial.necessary (q : Scene m r M T G H) {z : Design ℝ} (t : Trial z m r G H) :
    mean (r-1) H * z.ask (energy m r G H) ≤
      debt z n m r (excess r G H) (mean (r-1) H) (energy m r G H) (higherLoss m r G H) := by
  have hm := q.hm
  have hr := q.f.hr
  have a : 0 ≤ 2*upWeight m r-1 := by
    unfold upWeight
    linarith only [Weights.upper (by omega : 4 ≤ m) (by omega : 2 ≤ r)]
  have p := q.o.toPair
  have cap := inside q.f (by omega) p q.ls t.dom
  obtain ⟨P,Q,g⟩ := t.realize q
  have s := income q.f p cap g (by omega) q.ls a q.nonpos t.dev
  have b := q.credit cap g
  have c := fee_bound q g.cost
  have u := mul_le_mul_of_nonneg_left (cost_cover q t.prices t.res t.miss) g.pos
  dsimp only [debt] at s ⊢
  linarith only [s,b,c,u]

def Defeat (z : Design ℝ) (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  Trial z m r G H ∧ debt z n m r (excess r G H) (mean (r-1) H) (energy m r G H)
    (higherLoss m r G H) < mean (r-1) H * z.ask (energy m r G H)

def Sufficient : Prop := ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Scene m r M T G H → ∃ z, Defeat z m r G H

theorem close (w : Sufficient) : Goal := by
  intro n m r M T G H q
  obtain ⟨z,t,h⟩ := w q
  exact h.not_ge (t.necessary q)

#print axioms Trial.necessary
#print axioms close
end Erdos1020.Slice.Traces.Low
