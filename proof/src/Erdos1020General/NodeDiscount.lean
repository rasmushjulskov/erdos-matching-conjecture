import Erdos1020General.NodeWeight
import Erdos1020General.RankUpper

/-! Averaging against a decreasing price. The discount on a parent is controlled by one spectral square. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data}

variable (q : Scene m r M T G H)
include q

theorem discount_range (p : Data) (k : ℕ) :
    Probability r (nested (r-1) (discount p k m r G H)) := by
  intro X hx
  apply avg_range
  intro Y hy
  obtain ⟨hl,hu⟩ := parent_range q p k (Y := Y)
    (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)
  have a := (origin p k).le
  refine ⟨div_nonneg (sub_nonneg.mpr hu) a,div_le_one_of_le₀ ?_ a⟩
  exact (sub_le_self _ hl).trans (mul_le_of_le_one_right a (q.o.range Y).2)

theorem discount_mean (p : Data) (k : ℕ) :
    p.phi k 0 * ip (r-1) H (eps m r G H) - ip (r-1) (parent p k m r G H) (eps m r G H) =
      avgSlack m r G H*(value p k m r G H-p.phi k 0*mean (r-1) H) -
      p.phi k 0*ip r (nested (r-1) (discount p k m r G H)) (tail m r G H) := by
  have hr := q.f.hr
  unfold value
  rw [adj_extend (by omega) q.f.within.le,adj_extend (by omega) q.f.within.le]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_sub,← avg_mul_left,← avg_sub,← avg_mul_left,← avg_mul_left,← avg_sub]
  apply avg_congr
  intro Y hy
  dsimp only [discount,eps,parent]
  have pos := origin p k
  field_simp
  ring

theorem earning_eq (p : Data) (k : ℕ) :
    JointAvg r (earning p k m r G H) =
      Low.paid m r G H (weight p k m r G H)-ip (r-1) (parent p k m r G H) (eps m r G H) := by
  have hr := q.f.hr
  unfold Low.paid
  rw [couples (by omega) q.f.within.le,couples (by omega) q.f.within.le]
  unfold ip dot
  rw [← avg_sub]
  apply avg_congr
  intro Y hy
  dsimp only [extend,earning,parent]
  simp only [mul_sub,sub_mul,avg_sub,avg_mul_left]
  ring

theorem upper (p : Data) (k : ℕ) :
    let b := lowWeight (m+1) r
    JointAvg r (earning p k m r G H) ≤
      p.phi k 0*(b*energy m r G H + squarePrice (xParam m) (lo r (n-r)) b (higherLoss m r G H)) +
      avgSlack m r G H*(p.phi k 0*upWeight m r*excess r G H+value p k m r G H) := by
  have hm := q.hm
  have hr := q.f.hr
  have a := (origin p k).le
  have t := flow_ceiling q.f q.o.toPair q.ls (P := p.phi k) (fun u hu => p.phi_le k (p.safe le_rfl) hu)
  have h := mul_le_mul_of_nonneg_left (refund_bound q.f (by omega) G H (discount_range q p k)) a
  dsimp only [refund] at h
  have e : mean r (upperTest m r G H) = mean (r-1) H+upWeight m r*excess r G H := by
    rw [test_mean q.f.within.le,excess,Score,upWeight]
    ring
  rw [e] at h
  have u := mul_nonneg a (mul_nonneg (up_nonneg q.f.hm (by omega : 2 ≤ r))
    (pay_nonneg q.f q.ls q.o.toPair))
  rw [earning_eq q]
  change Low.paid m r G H (weight p k m r G H) ≤ _ at t
  dsimp only [squarePrice]
  linarith only [t,h,u,discount_mean q p k]

#print axioms discount_range
#print axioms discount_mean
#print axioms earning_eq
#print axioms upper
end Erdos1020.Slice.Traces.Peak.Nodes
