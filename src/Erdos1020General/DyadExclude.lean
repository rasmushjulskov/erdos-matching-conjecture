import Erdos1020General.DyadScore
import Erdos1020General.DyadCoverage
import Erdos1020General.CapsClose
import Erdos1020General.PencilComplete

/-! Use the checked variance bound and the six numerical tests to rule out all obstructions. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments
open EMC EMC.Spec
noncomputable section

variable {m r k : ℕ}

def Accepted (z : Region) (a : Wire.Area) :=
  ∃ t, setup a z = some t ∧ ∀ p ∈ group z a, ∃ b, (t.read p b).passes = true

def Passed := ∀ z, z ≠ Region.high → ∀ a, Accepted z a

def InputLaw := ∀ {p m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Encoded p m r

theorem verify_passed {h : Region → Spot → ByteArray} (ok : verify h = true) :
    Passed := by
  intro z hz a
  have v : z ∈ zones := by cases z <;> first | contradiction | simp [zones]
  have u : a ∈ areas := by cases a <;> simp [areas]
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok z v) a u
  change run z a (h z) = true at e
  unfold run at e
  split at e
  · contradiction
  rename_i t b
  exact ⟨t,b,fun p hp => ⟨h z p,List.all_eq_true.mp e p hp⟩⟩

namespace Passed

variable (b : Passed) (inputsOk : InputLaw)
include b inputsOk

theorem impossible (hm : 2 ≤ m) (hr : 3 ≤ r) {z : Region} (hz : z ≠ .high)
    {u : Setup ((m+1)*r-1) m r} (h : Admissible u z) : False := by
  obtain ⟨p,hp,e⟩ := cover z hm hr
  obtain ⟨t,setup,ok⟩ := b z hz p.area
  have mem : p ∈ group z p.area := List.mem_filter.mpr ⟨hp,by simp⟩
  obtain ⟨f,w⟩ := ok p mem
  exact reject_bytes hm hr h (inputsOk hm hr e) setup w

theorem no_loss (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Previous m r) :
    Excludes (m+1) r := by
  intro G H o
  obtain ⟨z,hz⟩ := (in_window hm hr rfl o s).some
  by_cases high : z = .high
  · subst z
    exact (Pencil.below_high (initial hm hr rfl) o.toOnLine s.rows).not_ge hz.2.2.1
  obtain ⟨u,h,_⟩ := realize hm hr rfl s o hz (Pencil.Calc.Caps.checked m hr z)
  exact b.impossible inputsOk hm hr high h

theorem base (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    have ex := b.no_loss inputsOk le_rfl (show 3 ≤ r+1 by omega) (Previous.pair (by omega) ih)
    exact ((excludes_iff u v).mp ex).chord u v

theorem analytic : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact b.no_loss inputsOk le_rfl hr (Previous.pair hr (b.base inputsOk _ (by omega)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact b.no_loss inputsOk (by omega) hr (Previous.major (by omega) smaller)

end Passed

end

#print axioms verify_passed
#print axioms Passed.impossible
#print axioms Passed.no_loss
#print axioms Passed.base
#print axioms Passed.analytic
end Erdos1020.Dyad
