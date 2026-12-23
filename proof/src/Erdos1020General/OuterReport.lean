import Erdos1020General.OuterBoost
import Erdos1020General.OuterVariance
import Erdos1020General.OuterPoint
import Erdos1020General.OuterGate

/-! Separate the initial scalar estimates from the sampling argument. In particular positivity of the mean difference is only needed after the band test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

structure Report where
  w : ℝ
  u : ℝ
  low : ℝ
  p : ℝ
  p' : ℝ
  s : ℝ
  bar : ℝ
  Q : ℝ
  E : ℝ

namespace Report

def charge (v : Report) (m r : ℕ) :=
  min (firstPrice m r) (secondPrice m r*(1-v.s)+firstLow m r*(v.p'/v.w))

def site (v : Report) (m r : ℕ) :=
  (1+xParam m)*(1-lowerFail (m+1) r)*(penalty (m+1) (r-1)*v.p+v.p')

def unit (v : Report) (m r : ℕ) :=
  xi m r*(v.charge m r*v.w)/(4*((1-lowerFail m r)/R r))

def shiftCost (v : Report) := max v.bar 0/v.Q

end Report

structure Budget (m r : ℕ) (v : Report) : Prop where
  hm : 96 ≤ m
  hr : 3 ≤ r
  window : 1/25 < v.w ∧ v.w ≤ 13001/50000
  mean : v.w ≤ v.u ∧ v.u ≤ 1
  top : v.w/(1-(1/(r:ℝ))*lowerFail (m+1) r*(1-v.w)) ≤ v.u
  bottom : v.low ≤ v.w*(1-(1/(r:ℝ))*(1-v.w))/(1-(1/(r:ℝ))*lowerFail (m+1) r*(1-v.w))
  fees : 0 ≤ v.p ∧ v.p ≤ v.p' ∧ 0 ≤ v.s ∧ v.s ≤ 1
  least : feeLow m r*v.p' ≤ lowerFail (m+1) r*v.low + upWeight (m+1) r*(1/10)
  eq : feeTop m r*v.p+feeLow m r*v.p' = v.s*v.w
  mean_shift : v.bar ≤ xParam m*(13/250*upWeight (m+1) r/(1-lowerFail (m+1) r))
  floor : xi m r-v.w*(1/R r+v.charge m r) ≤ v.Q
  norm : ∀ {u C C₁ s : ℝ}, 0 < u → u ≤ 1 → totalCap m r ≤ C → oneCap m r ≤ C₁ → s ≤ v.s →
    v.E ≤ energyCap (xParam m) C C₁ u s*v.w

def report (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) : Report :=
  ⟨mass m r G H T,avg (layer r T) (ind G),avg (layer (r-1) T) H,
    single r M (ind G) T,single (r-1) M H T,shareOne m r M T G H,shiftAvg m r M T G H,
    delta m r M T G H T,energy m r M T G H⟩

theorem report_budget (hm : 96 ≤ m) (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (g : Guards m r) (l : eMin (m+1) r ≤ excess r G H)
    (u : excess r G H ≤ eMin (m+1) r+1/10)
    (lo : 1/25 < mass m r G H T) (hi : mass m r G H T ≤ 13001/50000) :
    Budget m r (report m r M T G H) := by
  have pos := lt_trans (by norm_num : (0:ℝ) < 1/25) lo
  have hr := p.hr
  have hn := p.room
  have e := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have a : mass m r G H T ≤ avg (layer r T) (ind G) := by
    rw [gain_mean (by omega)]
    linarith only [mul_le_mul_of_nonneg_left (p.lower_mean o.toPair) e.le]
  obtain ⟨t,z⟩ := density_bounds p o.toPair
  obtain ⟨i,j,k,b,w⟩ := single_budget p o pos
  refine ⟨hm,hr,⟨lo,hi⟩,⟨a,(avg_range fun X _ => ind_range G X).2⟩,t,z,
    ⟨(single_range (ind_range _) _ _ _).1,i,j,k⟩,?_,w,shift_cap p o hm l u,Delta_bound p o g pos,
    fun h1 h2 h3 h4 h5 => variance_bound p o hm pos h1 h2 h3 h4 h5⟩
  apply b.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [u])
    (up_nonneg (by omega) (by omega)))

#print axioms report_budget
end Erdos1020.Slice.Traces.Outer
