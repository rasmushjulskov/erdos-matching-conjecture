import Erdos1020General.StampExchange
import Erdos1020General.DyadStatement

/-! A choice of twenty proved layouts gives a concrete table builder.
The independent proof of alignment suffices for the matching theorem.
If the generated groups also agree up to order, the two Boolean results
are equal on every input, including malformed inputs. -/

namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad
variable {a : Wire.Area} {z : Region} {t : Table} {l : Layouts} {w : Payload}

def used : Region → Bool
  | .high => false
  | _ => true

theorem used_iff : used z = true ↔ z ≠ Region.high := by cases z <;> simp [used]

def prepare (a : Wire.Area) (z : Region) (b : Layout) : Option Table :=
  if used z && decide (b.cols.size = width z) then do
    let c ← compile (reversed Gate.bank) b.palette
    return ⟨b,c,panels a z,denominator a z,costs a z⟩
  else none

def build (l : Layouts) : Builder := fun a z => prepare a z (l (root a z) z)

theorem prepare_ok {b : Layout} (e : prepare a z b = some t) :
    z ≠ Region.high ∧ b.cols.size = width z ∧ Recipe a z b t := by
  unfold prepare at e
  split at e
  · rename_i h
    obtain ⟨g,i⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨c,q,f⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨used_iff.mp g,of_decide_eq_true i,c,q,(Option.some.inj f).symm⟩
  contradiction

theorem Correct.faithful (h : Correct l) : Faithful (build l) := by
  intro a z t e
  obtain ⟨hz,width,recip⟩ := prepare_ok e
  exact Aligned.compiled (h.aligned a hz) width recip

theorem Correct.problem (h : Correct l) (ok : verifyWith (build l) w = true) : Problem :=
  (h.faithful.complete ok).problem

/-- An optional, stronger statement about how the original checker computes
a table. The mathematical implication above needs only the proved row identities. -/
def Generated (l : Layouts) := ∀ z, z ≠ Region.high → ∀ a,
  ∃ b, active a z = some b ∧ Exchange (l (root a z) z) b

theorem run_equal {b d : Layout} (hz : z ≠ Region.high) (f : active a z = some d)
    (e : Exchange b d) (v : Spot → ByteArray) :
    runWith (fun _ _ => prepare a z b) z a v = run z a v := by
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp f
  have len : b.cols.size = d.cols.size := by
    simpa only [List.length_map,Array.length_toList] using congrArg List.length e.columns
  have size := len.trans (checked_layout p).1
  have start : prepare a z b = (compile (reversed Gate.bank) d.palette).bind
      (fun c => some (Table.mk b c (panels a z) (denominator a z) (costs a z))) := by
    unfold prepare
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨used_iff.mpr hz,decide_eq_true size⟩),e.palette]
    rfl
  have finish : setup a z = (compile (reversed Gate.bank) d.palette).bind
      (fun c => some (Table.mk d c (panels a z) (denominator a z) (costs a z))) := by
    unfold setup
    rw [f]
    rfl
  unfold runWith run
  rw [start,finish]
  generalize compile (reversed Gate.bank) d.palette = q
  cases q with
  | none => rfl
  | some c =>
    change (group z a).all (fun p =>
      ((Table.mk b c (panels a z) (denominator a z) (costs a z)).read p (v p)).passes) =
      (group z a).all (fun p =>
      ((Table.mk d c (panels a z) (denominator a z) (costs a z)).read p (v p)).passes)
    rw [e.read]

theorem Generated.run (g : Generated l) (hz : z ≠ Region.high) (v : Spot → ByteArray) :
    runWith (build l) z a v = run z a v := by
  obtain ⟨d,f,e⟩ := g z hz a
  exact run_equal hz f e v

theorem Generated.same (g : Generated l) (w : Payload) :
    verifyWith (build l) w = verify w := by
  unfold verifyWith verify
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  have ne : z ≠ Region.high := by rintro rfl; simp [zones] at hz
  simp only [g.run ne]

#print axioms prepare_ok
#print axioms Correct.faithful
#print axioms Correct.problem
#print axioms run_equal
#print axioms Generated.same
end Erdos1020.Stamp.Atlas
