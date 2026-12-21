import Erdos1020General.RuleMarkRange

/-! The six exterior rates, their ordering, and the two weighted masses. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def z0 := v.get .z0
def z1 := v.get .z1
def t0 := v.get .t0
def t1 := v.get .t1
def p0 := v.get .p0
def p1 := v.get .p1
def pi := Score m (r-1) v.z0 v.z1
def gain := (1-lowerFail (m+1) r)*v.z0 + lowerFail (m+1) r*v.z1
def cost0 := (1-lowerFail (m+1) r)*v.z0 - upWeight (m+1) r*(v.e-eMin (m+1) r)
def cost1 := lowerFail (m+1) r*v.z1 + upWeight (m+1) r*(v.e-eMin (m+1) r)

end Book

theorem Admissible.read_pi (h : Admissible u z) :
    u.book.pi = exteriorAverage (m+1) r u.G u.H := by
  change Score m (r-1) (avg (layer r u.T) (ind u.G)) (avg (layer (r-1) u.T) u.H) = _
  rw [h.exterior]
  rfl

theorem Admissible.read_gain (h : Admissible u z) :
    u.book.gain = mass m r u.G u.H u.T := by
  rw [← h.frame.spent]
  change u.book.gain = u.book.cost0 + u.book.cost1
  unfold Book.gain Book.cost0 Book.cost1
  ring

theorem Admissible.rates (h : Admissible u z) :
    (0 ≤ u.book.z0 ∧ u.book.z0 ≤ 1) ∧ (0 ≤ u.book.z1 ∧ u.book.z1 ≤ 1) ∧
    (0 ≤ u.book.t0 ∧ u.book.t0 ≤ 1) ∧ (0 ≤ u.book.t1 ∧ u.book.t1 ≤ 1) ∧
    (0 ≤ u.book.p0 ∧ u.book.p0 ≤ 1) ∧ (0 ≤ u.book.p1 ∧ u.book.p1 ≤ 1) := by
  have g := ind_range u.G
  have b := h.line.range
  exact ⟨avg_range (S := layer r u.T) fun i _ => g i,
    avg_range (S := layer (r-1) u.T) fun i _ => b i,
    single_range g r u.M u.T,single_range b (r-1) u.M u.T,
    last_range g r u.last u.T,last_range b (r-1) u.last u.T⟩

theorem Admissible.coupled (h : Admissible u z) :
    u.book.z1 ≤ u.book.z0 ∧ u.book.t0 ≤ u.book.t1 ∧ u.book.p0 ≤ u.book.p1 ∧
    u.book.p0 ≤ 1-u.book.z0 ∧ u.book.p1 ≤ 1-u.book.z1 := by
  have p := h.frame
  have ht := p.room
  have hr := p.hr
  have a := p.order.disjoint
  have e := h.line.toPair
  exact ⟨increase e (by omega : 1 ≤ r) (by omega : r ≤ u.T.card),
    single_increase e (by omega : 2 ≤ r) (by omega) a,
    last_increase e (by omega : 2 ≤ r) (by omega) (disjoint_left.mp a h.last.mem),
    last_ceiling (decreasing_ind e.shifted) p.order h.last.mem (by omega : 1 ≤ r) (by omega),
    last_ceiling e.dec p.order h.last.mem (by omega : 1 ≤ r-1) (by omega)⟩

theorem Admissible.last_rates (h : Admissible u z) :
    (xParam m*u.book.p0 ≤ u.book.t0 ∧ u.book.t0 ≤ u.book.p0) ∧
    (xParam m*u.book.p1 ≤ u.book.t1 ∧ u.book.t1 ≤ u.book.p1) := by
  have hr := h.frame.hr
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact ⟨h.frame.last_bounds h.last (ind_range _) (decreasing_ind h.line.shifted) (t+1),
    h.frame.last_bounds h.last h.line.range h.line.dec t⟩

def highRate : Region → ℝ
  | .small => 7/50
  | .medium => 13/50
  | _ => 1

theorem Admissible.interval (h : Admissible u z) (hz : marked z = true) :
    baseRate z ≤ u.book.pi ∧ u.book.pi ≤ highRate z := by
  rw [h.read_pi]
  have t := h.region
  cases z <;> first | exact t.2 | contradiction

theorem Admissible.z0_range (h : Admissible u z) (hz : marked z = true) :
    baseRate z ≤ u.book.z0 ∧ u.book.z0 ≤ highRate z / upWeight m (r-1) := by
  have hr := h.frame.hr
  obtain ⟨l,w⟩ := h.interval hz
  have e := up_pos h.frame.hm (by omega : 2 ≤ r-1)
  have f := low_pos h.frame.hm (by omega : 2 ≤ r-1)
  have v := congrArg (fun x : ℝ => x*u.book.z0) (weight_sum m (r-1))
  simp only [Book.pi,Score] at l w
  constructor
  · linarith only [v,l,mul_le_mul_of_nonneg_left h.coupled.1 f.le]
  rw [le_div_iff₀ e]
  linarith only [w,mul_nonneg f.le h.rates.2.1.1]

theorem Admissible.gain_range (h : Admissible u z) :
    0 ≤ u.book.gain ∧ u.book.gain ≤ 1 := by
  rw [h.read_gain]
  refine avg_range fun X hx => ?_
  have e := h.frame.gain_range h.line.toPair hx
  exact ⟨e.1,e.2.trans (ind_range _ _).2⟩

#print axioms Admissible.read_pi
#print axioms Admissible.read_gain
#print axioms Admissible.rates
#print axioms Admissible.coupled
#print axioms Admissible.z0_range
#print axioms Admissible.gain_range
end Erdos1020.Slice.Traces.Moments
