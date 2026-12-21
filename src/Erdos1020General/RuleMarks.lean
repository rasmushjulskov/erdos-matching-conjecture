import Erdos1020General.RuleMargins

/-! Mark means and the variance decomposition, including both ends of the cut. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def sep := v.get .sep
def cut := v.get .z
def tail (j : ℕ) := v.S j - v.mark j
def meanTail := -Traces.ratio m r * v.q
def vm := v.mark 2 - markScale n m r * v.q^2
def va := v.tail 2 - markScale n m r * Traces.ratio m r * v.q^2
def quad (b : ℝ) := (b+v.sep)*v.q-b*v.sep-v.mark 2/markScale n m r

end Book

def bottomMark (n m r : ℕ) (z : Region) := -Traces.ratio m r * topCap n m r z

theorem read_mark (u : Setup n m r) (j : ℕ) :
    u.book.mark j = powMass (kap n r) u.M u.c j := rfl

theorem Admissible.read_tail (h : Admissible u z) (j : ℕ) :
    u.book.tail j = powMass (kap n r) u.T u.c j := by
  rw [Book.tail,read_S,read_mark,pow_join h.frame,add_sub_cancel_left]

theorem Admissible.scale_pos (h : Admissible u z) : 0 < markScale n m r := by
  have hm := h.frame.hm
  exact mul_pos h.frame.kap_pos (by positivity)

theorem Admissible.read_q (h : Admissible u z) : u.book.q = avg u.M u.c := by
  rw [Book.q,read_mark,mass_one,h.frame.size,mul_comm (m:ℝ)]
  exact mul_div_cancel_left₀ _ h.scale_pos.ne'

theorem zero_sum (u : Setup n m r) : ∑ i, u.c i = 0 := label_zero _ _ _ _

theorem Admissible.meanTail (h : Admissible u z) : u.book.meanTail = avg u.T u.c := by
  rw [Book.meanTail,h.read_q,h.frame.mean_balance (zero_sum u)]

theorem Admissible.vm (h : Admissible u z) :
    u.book.vm = spread (kap n r) u.M u.c := by
  rw [Book.vm,h.read_q,read_mark,h.frame.mark_two]

theorem Admissible.va (h : Admissible u z) :
    u.book.va = spread (kap n r) u.T u.c := by
  rw [Book.va,h.read_q,h.read_tail,h.frame.other_two (zero_sum u)]

theorem Admissible.split (h : Admissible u z) :
    0 ≤ u.book.vm ∧ 0 ≤ u.book.va ∧
    u.book.vm + u.book.va + markScale n m r*(1+Traces.ratio m r)*u.book.q^2 = u.book.energy := by
  rw [h.vm,h.va,h.read_q,read_energy]
  exact ⟨spread_nn h.frame.kap_pos.le _ _,spread_nn h.frame.kap_pos.le _ _,
    h.frame.total_two (zero_sum u)⟩

theorem Admissible.separates (h : Admissible u z) :
    Separates u.M u.T u.c u.book.sep ∧ Separates u.M u.T u.c u.book.cut := by
  have ord : Antitone u.c := h.frame.ordered h.line.toPair
  exact ⟨h.frame.at_last ord h.last,h.frame.at_first ord h.next⟩

theorem Admissible.upperCap (h : Admissible u z) :
    u.book.ceilingSharp ≤ topCap n m r z := by
  obtain ⟨l,g,_⟩ := box_endpoints h.region
  rw [h.ceilingSharp]
  exact (h.frame.region_caps h.line l g u.last).2.2

theorem Admissible.ordering (h : Admissible u z) :
    0 ≤ u.book.q ∧ bottomMark n m r z ≤ u.book.meanTail ∧
    u.book.meanTail ≤ u.book.cut ∧ u.book.cut ≤ u.book.sep ∧
    u.book.sep ≤ u.book.q ∧ u.book.q ≤ u.book.ceilingSharp := by
  have a := h.frame.cut_bounds (zero_sum u) h.separates.1
    (fun i _ => (h.pointBounds i).2.1)
  have b := h.frame.cut_bounds (zero_sum u) h.separates.2
    (fun i _ => (h.caps i).2)
  rw [Book.meanTail,h.read_q]
  exact ⟨a.1,b.2.1,b.2.2.1,h.separates.2.1 u.last h.last.mem,a.2.2.2.1,a.2.2.2.2⟩

theorem Admissible.mark_bounds (h : Admissible u z) (i : Fin n) (hi : i ∈ u.M) :
    bottomMark n m r z ≤ u.c i ∧ u.c i ≤ u.book.ceilingSharp := by
  obtain ⟨_,a,b,c,_,_⟩ := h.ordering
  exact ⟨a.trans (b.trans (c.trans (h.separates.1.1 i hi))),(h.pointBounds i).2.1⟩

theorem Admissible.quad (h : Admissible u z) {b : ℝ} (hb : u.book.ceilingSharp ≤ b) :
    0 ≤ u.book.quad b := by
  rw [Book.quad,h.read_q,read_mark]
  exact sub_nonneg.mpr (h.frame.top_two h.separates.1.1
    (fun i _ => (h.pointBounds i).2.1.trans hb)).1

theorem Admissible.mean_bound (h : Admissible u z) :
    u.book.vm / markScale n m r ≤
      (topCap n m r z-u.book.q)*(u.book.q-bottomMark n m r z) := by
  rw [h.vm,h.read_q]
  exact (h.frame.top_two (c := u.c) (fun i hi => (h.mark_bounds i hi).1)
    (fun i _ => (h.caps i).2)).2

#print axioms Admissible.read_q
#print axioms Admissible.split
#print axioms Admissible.ordering
#print axioms Admissible.quad
#print axioms Admissible.mean_bound
end Erdos1020.Slice.Traces.Moments
