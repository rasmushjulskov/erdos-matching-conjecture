import Erdos1020General.DyadJoin
import Erdos1020General.StampDone
import Erdos1020General.TripleRest

/-! A table may be computed by the original verifier or supplied as
literals together with its proof. The roster, point reader, binary
payload, signs, and final theorem are the same in both modes. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments
open Erdos1020.Dyad EMC EMC.Spec
variable {a : Wire.Area} {z : Region} {t : Table} {b : Builder} {w : Payload}
variable {m r k n : ℕ}

def Sound (a : Wire.Area) (z : Region) (t : Table) : Prop :=
  ∀ p : Spot, p.area = a → ∀ v, (t.read p v).passes = true → Pocket.Done z p

def Faithful (b : Builder) : Prop :=
  ∀ a z t, b a z = some t → Sound a z t

theorem standard_ok : Faithful setup := by
  intro a z t h p e v ok
  subst a
  exact Pocket.done_of_bytes h ok

theorem Aligned.sound (b : Aligned a z t.layout)
    (s : ∀ {p : Spot}, p.area = a → ∀ {m r}, Encoded p m r →
      ∀ {v}, (t.read p v).passes = true → Strict m r z t.layout) :
    Sound a z t := by
  intro p e v ok
  subst a
  exact b.done fun hm hr hp => s rfl (input_law hm hr hp) ok

theorem Aligned.compiled {l : Layout} (b : Aligned a z l)
    (cols : l.cols.size = width z) (q : Recipe a z l t) : Sound a z t := by
  intro p e v ok
  subst a
  exact b.bytes cols q ok

private def regionEq : DecidableEq Region := by
  intro i j
  cases i <;> cases j <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

attribute [local instance] regionEq

def install (b : Builder) (a : Wire.Area) (z : Region) (t : Table) : Builder :=
  fun i j => if i = a ∧ j = z then some t else b i j

theorem Faithful.install (h : Faithful b) (s : Sound a z t) :
    Faithful (Stamp.install b a z t) := by
  intro i j u e
  unfold Stamp.install at e
  split at e
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain rfl := Option.some.inj e
    exact s
  exact h i j u e

theorem Faithful.tests (good : Faithful b) (ok : Success b) : Pocket.Shorter.Tests := by
  intro z hz p hp
  have mem : p ∈ roster z := (List.mem_filter.mp (List.mem_filter.mp
    (List.mem_filter.mp hp).1).1).1
  obtain ⟨t,c,g⟩ := ok z hz p.area
  obtain ⟨v,e⟩ := g p (List.mem_filter.mpr ⟨mem,by simp⟩)
  exact good _ _ _ c p rfl v e

theorem Faithful.complete (good : Faithful b) (ok : verifyWith b w = true) :
    AnalyticInput :=
  (good.tests ((success_iff b).mpr ⟨w,ok⟩)).complete.complete.analytic

theorem Faithful.matching (good : Faithful b) (ok : verifyWith b w = true)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  (good.complete ok).matching r k hr hk

theorem Faithful.winners (good : Faithful b) (ok : verifyWith b w = true)
    (hk : 2 ≤ k) (hr : 1 ≤ r) {F : Family n} (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Rigidity.Winners k r F :=
  Rigidity.characterization (good.complete ok) hk hr u

#print axioms standard_ok
#print axioms Aligned.sound
#print axioms Aligned.compiled
#print axioms Faithful.install
#print axioms Faithful.tests
#print axioms Faithful.complete
#print axioms Faithful.matching
#print axioms Faithful.winners
end Erdos1020.Stamp
