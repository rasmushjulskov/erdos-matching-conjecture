import Erdos1020General.NodeTotal
import Erdos1020General.PeakPressure

/-! The third power sum of the labels is controlled by a support bound, and by the mean of the marked labels. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data} {C S K q z w : ℝ}

/-! The mean square of a uniform label. -/
def spreadSq (n m r : ℕ) (G : Family n) (H : Row n → ℝ) := sums m r 2 G H/n

theorem normF_infl (f : Frame m r M T) : normF m r ≤ inflation n r ∧ 1 ≤ inflation n r := by
  have hr := f.hr
  have hm := f.hm
  have e := f.ext_eq
  have a : (r:ℝ) < n := by exact_mod_cast f.within
  have b := pop_cast f
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have c : (n:ℝ) = m*r+r-1 := by unfold extensions at e; linarith only [e]
  have d : normF m r = (n:ℝ)/(m*r) := by rw [b]; field_simp
  have g : 0 < (n:ℝ)-r := sub_pos.mpr a
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  constructor
  · rw [d,inflation,div_le_div_iff₀ (by positivity) g]
    have : (n:ℝ) - r = m*r-1 := by linarith only [c]
    rw [this]
    linarith only [c,r1]
  · rw [inflation,le_div_iff₀ g]
    linarith only [r1]

theorem spread_eq (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    spreadSq n m r G H = 1/(r:ℝ)*inflation n r*energy m r G H := by
  have hr := f.hr
  have hn := f.within
  have r0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e := inflate_kap (n := n) (by omega : 1 ≤ r) hn
  rw [spreadSq,energy_sum,mul_assoc,← mul_assoc (inflation n r),e]
  field_simp

theorem sums_nn (G : Family n) (H : Row n → ℝ) : 0 ≤ sums m r 2 G H :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sums_spread (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    sums m r 2 G H = n*spreadSq n m r G H := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (by have := f.within; omega : 0 < n)
  rw [spreadSq,mul_div_cancel₀ _ n0.ne']

/-! Expand a cubic of the labels, whose sum is zero. -/
theorem cubic_sum (G : Family n) (H : Row n → ℝ) (l z : ℝ) :
    ∑ i, (label m r G H i-l)*(label m r G H i+z)^2 =
      sums m r 3 G H+(2*z-l)*sums m r 2 G H-l*(n*z^2) := by
  have e : ∀ i, (label m r G H i-l)*(label m r G H i+z)^2 =
      label m r G H i^3+(2*z-l)*label m r G H i^2+(z^2-2*l*z)*label m r G H i-l*z^2 := by
    intro i; ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,label_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sums]
  ring

variable (f : Frame m r M T)
include f

/-! A cap on the labels gives the simplest bound for the cubic condition. -/
theorem support_cap (h : Match p m r G H) (cap : ∀ i, label m r G H i ≤ p.C) :
    sums m r 3 G H ≤ p.κ*sums m r 2 G H := by
  let w := spreadSq n m r G H
  have w0 : 0 ≤ w := div_nonneg (sums_nn _ _) (Nat.cast_nonneg _)
  have c0 := p.cp
  have t : ∑ i, (label m r G H i-p.C)*(label m r G H i+w/p.C)^2 ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cap i)) (sq_nonneg _)
  rw [cubic_sum] at t
  have e : p.C*(n*(w/p.C)^2) = w/p.C*sums m r 2 G H := by
    rw [sums_spread f]; unfold w; field_simp
  rw [e] at t
  have j : p.d ≤ w/p.C := by
    rw [Data.d,Data.a,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ c0.le
    unfold w
    rw [spread_eq f,h.v,h.j,Low.failure f.hr]
    apply mul_le_mul_of_nonneg_right _ (h.v ▸ p.vp.le)
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (normF_infl f).1 (Nat.cast_nonneg _)
  have k := mul_le_mul_of_nonneg_right j (sums_nn (m := m) (r := r) G H)
  rw [Data.κ]
  linarith only [t,k]

/-! Separate the marks from the exterior at the last marked label. -/
theorem marked_cubic (o : OnLine (m+1) r G H) (cap : ∀ i, label m r G H i ≤ S) (hz : 0 ≤ z) :
    ∃ l, -Traces.ratio m r*markMean m r M G H ≤ l ∧ l ≤ markMean m r M G H ∧
      sums m r 3 G H+2*z*sums m r 2 G H ≤
        l*(sums m r 2 G H+n*z^2)+(S+z)^2*(m*(markMean m r M G H-l)) := by
  obtain ⟨i,hi⟩ := f.last
  have sep := f.at_last (f.ordered o.toPair) hi
  have b := f.cut_bounds (label_zero m r G H) sep (fun i _ => cap i)
  refine ⟨_,b.2.2.1,b.2.2.2.1,?_⟩
  let l := label m r G H i
  have t : ∑ j, (label m r G H j-l)*(label m r G H j+z)^2 ≤
      (S+z)^2*∑ j ∈ M, (label m r G H j-l) := by
    rw [← f.all,sum_union f.order.disjoint,mul_sum]
    have neg : ∑ j ∈ T, (label m r G H j-l)*(label m r G H j+z)^2 ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (sep.2 j hj)) (sq_nonneg _)
    refine (add_le_of_nonpos_right neg).trans (sum_le_sum fun j hj => ?_)
    rw [mul_comm]
    have d := sub_nonneg.mpr (sep.1 j hj)
    have low : -(S+z) ≤ label m r G H j+z := by
      have k := f.ratio_bounds
      have s0 := b.1.trans b.2.2.2.2
      have u := mul_le_mul_of_nonneg_right k.2 s0
      linarith only [b.2.1,b.2.2.1,sep.1 j hj,u,hz]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' low (add_le_add_left (cap j) z)) d
  have s : ∑ j ∈ M, (label m r G H j-l) = m*(markMean m r M G H-l) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,K5M2.sum_eq_card_mul_avg,f.size,markMean]
    ring
  rw [cubic_sum,s] at t
  unfold l at t
  linarith only [t]

/-! Both endpoints of the separating label obey the same proportional bound. -/
theorem marked_cap (o : OnLine (m+1) r G H) (cap : ∀ i, label m r G H i ≤ S) (hz : 0 ≤ z)
    (hq : markMean m r M G H ≤ q) (K0 : 0 ≤ K)
    (first : spreadSq n m r G H+z^2 ≤ K*spreadSq n m r G H)
    (second : Traces.ratio m r*(S^2+2*S*z) ≤ (K+Traces.ratio m r)*spreadSq n m r G H) :
    sums m r 3 G H ≤ (q*K-2*z)*sums m r 2 G H := by
  obtain ⟨l,l0,l1,h⟩ := marked_cubic f o cap hz
  let t := Traces.ratio m r
  let a := markMean m r M G H
  let w := spreadSq n m r G H
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have t0 : 0 < t := f.ratio_bounds.1
  have a0 : 0 ≤ a := by
    have := l0.trans l1
    change -t*a ≤ a at this
    by_contra! g
    linarith only [this,mul_neg_of_pos_of_neg t0 g,g]
  have w0 : 0 ≤ w := div_nonneg (sums_nn _ _) n0
  have mt : (m:ℝ)*(1+t) = t*n := by
    have c : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr f.nonempty.2
    have g : (n:ℝ) = m+T.card := by
      have := card_union_of_disjoint f.order.disjoint
      rw [f.all,card_univ,Fintype.card_fin,f.size] at this
      exact_mod_cast this
    unfold t
    rw [f.ratio_eq,g]
    field_simp
    ring
  rw [sums_spread f] at h ⊢
  -- interpolate between the two endpoints
  have i : l*(n*w+n*z^2)+(S+z)^2*(m*(a-l)) ≤ a*(K*(n*w)) := by
    have u := mul_le_mul_of_nonneg_left first n0
    have v := mul_le_mul_of_nonneg_left second n0
    change n*(w+z^2) ≤ n*(K*w) at u
    change n*(t*(S^2+2*S*z)) ≤ n*((K+t)*w) at v
    have x := mul_le_mul_of_nonneg_left u (show 0 ≤ l+t*a by linarith only [l0])
    have y := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr l1)
    apply le_of_mul_le_mul_left _ (show 0 < 1+t by linarith only [t0])
    linear_combination x+y+(S+z)^2*(a-l)*mt
  have j := mul_le_mul_of_nonneg_right hq (mul_nonneg K0 (mul_nonneg n0 w0))
  change sums m r 3 G H+2*z*(n*w) ≤ l*(n*w+n*z^2)+(S+z)^2*(m*(a-l)) at h
  linarith only [h,i,j]

/-! Convert a proportional third moment bound to the parameter of the price. -/
omit f in
theorem price_cap (cap : sums m r 3 G H ≤ K*sums m r 2 G H)
    (e : K*p.C+p.j*p.v ≤ p.C^2) : sums m r 3 G H ≤ p.κ*sums m r 2 G H := by
  apply cap.trans (mul_le_mul_of_nonneg_right _ (sums_nn _ _))
  apply le_of_mul_le_mul_right _ p.cp
  rw [Data.κ]
  have := p.c_d
  linarith only [e,this]

#print axioms spread_eq
#print axioms support_cap
#print axioms marked_cap
#print axioms price_cap
end Erdos1020.Slice.Traces.Peak.Nodes
