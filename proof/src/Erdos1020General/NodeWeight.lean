import Erdos1020General.NodeValid
import Erdos1020General.PeakBefore
import Erdos1020General.RankIncome

/-! Support and range of the price on extensions of a lower row. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data}

structure Match (p : Data) (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  j : p.j = 1-inclusion m r
  v : p.v = energy m r G H

theorem Match.lam (h : Match p m r G H) : p.lam = inclusion m r := by
  rw [Data.lam,h.j,sub_sub_cancel]

theorem Match.tau (h : Match p m r G H) : p.tau = odds m r := by
  rw [Data.tau,h.lam,h.j,odds]

def weight (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  p.phi k (slack m r G H X)

def earning (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  H Y*(flow m r G H X Y-eps m r G H Y)*weight p k m r G H X

def parent (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  H Y*extend Y (weight p k m r G H)

def discount (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  (p.phi k 0*H Y-parent p k m r G H Y)/p.phi k 0

def value (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ip r (nested (r-1) H) (weight p k m r G H)

def norm (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  lowWeight (m+1) r * (energy m r G H+xParam m^2*higherLoss m r G H)

theorem origin (p : Data) (k : ℕ) : 0 < p.phi k 0 := p.phi_pos _ (p.safe le_rfl)

variable (q : Scene m r M T G H)
include q

theorem through (_hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < H Y)
    (hx : X ∈ space r (Fin n)) (sub : Y ∈ layer (r-1) X) : 0 ≤ slack m r G H X := by
  have hr := q.f.hr
  obtain ⟨i,no,eq⟩ := difference_one (by omega) hx sub
  apply (q.o.localizes q.f.hm (by omega) q.f.ground q.ls _ _).1
  rw [eq]
  exact q.o.insert pos no

theorem parent0 (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < H Y) : 0 ≤ Low.Z m r G H Y := by
  rw [← w_id q.f.hm q.f.hr]
  exact mul_nonneg (incl_pos q.f.hm q.f.hr).le (parent_positive q.f q.o.toPair q.ls hy pos)

theorem parent_range (p : Data) (k : ℕ) (hy : Y ∈ space (r-1) (Fin n)) :
    0 ≤ parent p k m r G H Y ∧ parent p k m r G H Y ≤ p.phi k 0*H Y := by
  rw [parent,mul_comm (p.phi k 0)]
  rcases (q.o.range Y).1.eq_or_lt with e|e
  · simp [← e]
  have hr := q.f.hr
  have u := card_pos.mpr (Clip.space_free q.f.within hy)
  have f : ∀ I ∈ layer 1 Yᶜ, 0 ≤ slack m r G H (Y∪I) := by
    intro I hi
    have h := Outer.on_extension (by omega) hy hi
    exact through q hy e h.1 h.2
  refine ⟨mul_nonneg e.le (div_nonneg (sum_nonneg fun I hi =>
    (p.phi_pos k (p.safe (f I hi))).le) (Nat.cast_nonneg _)),?_⟩
  apply mul_le_mul_of_nonneg_left _ e.le
  unfold extend
  rw [← avg_const (powersetCard_nonempty.mpr u) (p.phi k 0)]
  exact avg_mono fun I hi => p.phi_le k (p.safe le_rfl) (f I hi)

#print axioms Match.tau
#print axioms through
#print axioms parent_range
end Erdos1020.Slice.Traces.Peak.Nodes
