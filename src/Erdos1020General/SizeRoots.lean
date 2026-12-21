import Erdos1020General.SizePair

/-! Rational square root bounds in the file format and application to the joint list. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {z : Region}

def root (u : Draw.Data) (j : ℕ) : ℚ :=
  (Nat.sqrt ((entries u.m (2*j)).num.toNat - 1) + 1 : ℕ)

def rootCheck (u : Draw.Data) :=
  ∀ j ∈ range 5, 0 < root u j ∧ entries u.m (2*j) ≤ root u j ^ 2

instance (u : Draw.Data) : Decidable (rootCheck u) := by
  unfold rootCheck; infer_instance

set_option maxHeartbeats 1500000 in
theorem root_profiles (i : ℕ) (hi : i ≤ 8) : rootCheck (profile i) := by
  interval_cases i <;> decide +kernel

theorem root_bound (k r : ℕ) (z : Region) (j : ℕ) (hj : j ≤ 4) :
    let u := values k r z
    0 < (root u j:ℝ) ∧ liftRow u.m (2*j) ≤ (root u j:ℝ)^2 := by
  dsimp only [liftRow,values]
  exact_mod_cast root_profiles _ (numberFor_le k r z) j (mem_range.mpr (by omega))

theorem pair_root (p : Frame m r M T) (o : Pair (m+1) r G H)
    (h : Limits r (label m r G H) (values (m+1) r z).cap (values (m+1) r z).variance)
    (i j : Fin 12) :
    let u := values (m+1) r z
    let d := (root u (degree i):ℝ) * (root u (degree j):ℝ)
    let F := jointRows m r G H
    |linearGram r (F i) (F j)| ≤ d ∧ |ip r (D r (F i)) (F j)| ≤ d := by
  have a := root_bound (m+1) r z (degree i) (code_size i).2
  have b := root_bound (m+1) r z (degree j) (code_size j).2
  exact joint_pair p o h (certified _ _ _) i j a.1.le b.1.le a.2 b.2

#print axioms root_profiles
#print axioms root_bound
#print axioms pair_root
end Erdos1020.Slice.Traces.Moments
