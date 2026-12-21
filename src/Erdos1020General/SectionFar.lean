import Erdos1020General.SectionPacket
import Erdos1020General.MomentSetup

/-! The interface from scalar contradictions to the actual regional
setup. The rank and matching size restrictions are separate inputs. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces Traces.Moments

theorem excluded {u : Setup n k r} (hk : 3 ≤ k) (check : Finish n k r) :
    ¬ Admissible u .far := by
  intro o
  exact far o.frame hk o.previous.rows o.line o.region.1
    ((show excess r u.G u.H ≤ 61/100 from o.region.2.1).trans_lt (by norm_num)) check

def Reviewed (k r : ℕ) : Prop :=
  (k = 4 ∧ r ≤ 6) ∨ (k = 5 ∧ r ≤ 8) ∨ (k = 6 ∧ r ≤ 15) ∨ (k = 7 ∧ r ≤ 48) ∨
    (8 ≤ k ∧ k ≤ 15)

def Table := ∀ k r, 3 ≤ r → Reviewed k r → Finish ((k+1)*r-1) k r

theorem table_exclusion (c : Table) (hr : 3 ≤ r) (band : Reviewed k r)
    {u : Setup ((k+1)*r-1) k r} : ¬ Admissible u .far :=
  excluded (by unfold Reviewed at band; omega) (c k r hr band)

#print axioms excluded
#print axioms table_exclusion
end Erdos1020.Slice.Ordered.Sections
