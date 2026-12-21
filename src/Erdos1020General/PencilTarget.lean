import Erdos1020General.ReduceAll

/-! A uniform variance bound replaces the high region in both inductions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains Moments

def Threshold : Prop :=
  ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Frame m r M T → OnLine (m+1) r G H → LSStatement m r →
      energy m r G H < 11/10 * (coordinates (m+1) r G H).vStar

structure SixRegions : Prop where
  main : ∀ z, z ≠ Region.high → Claims (Numeric z) (plan z)
  three : ∀ z, z ≠ Region.high → ThreeClaims (Numeric z 3) (Domains.tri z)

theorem SixRegions.signed (w : SixRegions) {k : ℕ} (hk : 3 ≤ k) (hr : 3 ≤ r)
    {z : Region} (hz : z ≠ .high) : Signed z k r := by
  apply Numeric.signed
  rcases hk.eq_or_lt with rfl|u
  · rcases Nat.lt_or_ge r 24 with h|h
    · exact (w.three z hz).grid r hr h
    obtain ⟨t,mem,contains⟩ := reaches (tri_valid z) h
    exact (w.three z hz).line t mem r contains
  exact Plan.covers (plan_valid z) (w.main z hz) _ _ u hr

theorem SixRegions.no_loss (w : SixRegions) (t : Threshold)
    (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Previous m r) : Excludes (m+1) r := by
  intro G H o
  obtain ⟨z,hz⟩ := (in_window hm hr rfl o s).some
  by_cases high : z = .high
  · subst z
    exact (t (initial hm hr rfl) o.toOnLine s.rows).not_ge hz.2.2.1
  exact (w.signed (by omega : 3 ≤ m+1) hr high).excludes hm hr s rfl o hz

theorem SixRegions.base (w : SixRegions) (t : Threshold) (r : ℕ) (hr : 2 ≤ r) :
    LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    have ex := w.no_loss t le_rfl (show 3 ≤ r+1 by omega) (Previous.pair (by omega) ih)
    exact ((excludes_iff u v).mp ex).chord u v

theorem SixRegions.conclusion (w : SixRegions) (t : Threshold) : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact w.no_loss t le_rfl hr (Previous.pair hr (w.base t _ (by omega)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact w.no_loss t (by omega) hr (Previous.major (by omega) smaller)

theorem SixRegions.sizes (w : SixRegions) (t : Threshold) (n r k : ℕ) (hr : 1 ≤ r)
    (hk : 2 ≤ k) : f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (w.conclusion t).sizes n r k hr hk

theorem SixRegions.equality (w : SixRegions) (t : Threshold)
    {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  (w.conclusion t).equality hk hr pop

#print axioms SixRegions.signed
#print axioms SixRegions.no_loss
#print axioms SixRegions.sizes
#print axioms SixRegions.equality
end Erdos1020.Slice.Traces.Pencil
