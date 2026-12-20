import Erdos1020General.CertRegions
import Erdos1020General.ChordClique

/-! Plug the spectral and density estimates into the seven-region split.
The numerical conditions in WeightBounds concern two integer parameters
only. The exterior and energy lower bounds are separate inputs. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

structure WeightBounds (k r : ℕ) : Prop where
  third : 1/3 ≤ lowWeight (k+1) r
  gap : ∀ e h, 0 ≤ e → e < 1 → h = upWeight (k+1) r * (1-e) →
    cliqueTest k r e h → 13/50 ≤ h

def EnergyInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller (k+1) r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ), Obstruction (k+1) r G H →
      excess r G H ≤ 61/100 → floorV (k+1) r ≤ energy k r G H

def ExteriorInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller (k+1) r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ), Obstruction (k+1) r G H →
      3/100 ≤ exteriorAverage (k+1) r G H

theorem Pair.exterior_range (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 3 ≤ r) :
    0 ≤ exteriorAverage (k+1) r G H ∧ exteriorAverage (k+1) r G H ≤ 1 :=
  score_range hk (by omega) (avg_range fun X _ => ind_range G X) (avg_range fun Y _ => p.range Y)

theorem Obstruction.excess_cap (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (w : WeightBounds k r) : excess r G H ≤ 61/100 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := (p.gap_prob (by omega)).mean_range.1
  rw [gap_mean hn.le] at e
  have lt := (p.nontrivial (by omega) (by omega)).1
  have d := w.gap _ _ e lt p.densities.2 (p.clique hk hr pop ls)
  rw [p.densities.2,upWeight] at d
  linarith only [d,mul_le_mul_of_nonneg_right w.third (sub_nonneg.mpr lt.le)]

theorem assemble_windows (w : ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → WeightBounds k r)
    (energyInput : EnergyInput) (exteriorInput : ExteriorInput) : BoundsInput := by
  intro k r hk hr s G H p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have m : 3 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have h : 2 ≤ k := by omega
  have cap := p.excess_cap m hr rfl (s hk).1 (w k r m hr)
  have hn := (off_size h t (n := (k+1)*r-1) rfl).2.1
  exact ⟨p.edge (by omega) t rfl,cap,energyInput k r m hr s G H p cap,
    p.energy_cap h t hn (w k r m hr).third,exteriorInput k r m hr s G H p,
    (p.exterior_range h hr).2⟩

#print axioms Pair.exterior_range
#print axioms Obstruction.excess_cap
#print axioms assemble_windows
end Erdos1020.Slice
