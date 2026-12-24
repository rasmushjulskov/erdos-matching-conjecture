import Erdos1020General.StampTwin
import Erdos1020General.StampPlan
import Erdos1020General.StampBridge

/-! Twenty presentations suffice for the thirty groups in the full
arithmetic check. A group can still use its own parameters and bytes. -/

namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Erdos1020.Dyad
open Common
variable {a b : Wire.Area} {z : Region} {s : Point} {i j d n : ℕ}

def root (a : Wire.Area) (z : Region) : Wire.Area :=
  match a with
  | .x => .grid
  | .y => if marked z then .y else .grid
  | .corner => match z with | .far => .grid | _ => .corner
  | _ => a

def groups (z : Region) := areas.filter fun a => decide (root a z = a)

theorem count : (zones.flatMap groups).length = 20 := by decide +kernel

theorem included (a : Wire.Area) (z : Region) : root a z ∈ groups z := by
  cases a <;> cases z <;> decide +kernel

theorem same (a : Wire.Area) (z : Region) : Twin (root a z) a z := by
  have self (j : Wire.Area) (v : Region) : Twin j j v :=
    ⟨⟨rfl,rfl,rfl⟩,fun _ _ => rfl⟩
  cases a with
  | x => exact grid_x z
  | y =>
    cases h : marked z
    · simpa only [root,h,Bool.false_eq_true,↓reduceIte] using grid_y z h
    · simpa only [root,h,↓reduceIte] using self .y z
  | four => exact self .four z
  | grid => exact self .grid z
  | corner => cases z <;> first | exact far_corner | exact self .corner _

def Shared (a : Wire.Area) (z : Region) (t : Layout) :=
  ∀ b, root b z = a → Aligned b z t

theorem share {c : Print.Columns} {p : Palette} {l : Pocket.Fast.Batch} {k : ℕ}
    (h : Interval a z (Print.palette k p) (Print.source c) 0 n d l)
    (len : n = size a z) (num : d = (Pocket.Fast.unpack (Print.source c)).length) :
    Shared a z (Print.layout k p c) := by
  intro b e
  subst a
  exact (same b z).layout h len num

theorem low : Shared .grid .low Archive.Low.layout := by
  intro b e
  cases b with
  | grid => exact Archive.Low.aligned
  | x => exact Archive.Low.alignedX
  | y => exact Archive.Low.alignedY
  | _ => contradiction

abbrev Layouts := Wire.Area → Region → Layout

def Correct (l : Layouts) := ∀ z, z ≠ Region.high → ∀ a ∈ groups z, Shared a z (l a z)

def Signs (l : Layouts) :=
  ∀ z, z ≠ Region.high → ∀ p ∈ Pocket.Shorter.todo z,
    ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r z (l (root p.area z) z)

theorem Correct.aligned {l : Layouts} (h : Correct l) (a : Wire.Area)
    (hz : z ≠ .high) : Aligned a z (l (root a z) z) :=
  h z hz _ (included a z) a rfl

theorem Correct.tests {l : Layouts} (h : Correct l) (g : Signs l) :
    Pocket.Shorter.Tests := by
  intro z hz p hp
  exact Aligned.done (h.aligned p.area hz) (g z hz p hp)

theorem Correct.complete {l : Layouts} (h : Correct l) (g : Signs l) : AnalyticInput :=
  (h.tests g).complete.complete.analytic

/-- The arithmetic may supply different compilation data for each
area, but must use the proved layout of its representative. -/
def Reflects (l : Layouts) (build : Builder) :=
  ∀ a z t, z ≠ Region.high → build a z = some t →
    t.layout = l (root a z) z ∧ ∀ {p : Spot}, p.area = a →
    ∀ {m r}, Encoded p m r → ∀ {v}, (t.read p v).passes = true → Strict m r z t.layout

theorem Correct.from_bytes {l : Layouts} {build : Builder}
    (h : Correct l) (g : Reflects l build) (ok : Success build) :
    AnalyticInput := by
  apply h.complete
  intro z hz p hp m r hm hr e
  have mem : p ∈ roster z := (List.mem_filter.mp (List.mem_filter.mp
    (List.mem_filter.mp hp).1).1).1
  obtain ⟨t,c,d⟩ := ok z hz p.area
  obtain ⟨_,yes⟩ := d p (List.mem_filter.mpr ⟨mem,by simp⟩)
  obtain ⟨eq,s⟩ := g _ _ _ hz c
  rw [← eq]
  exact s rfl (input_law hm hr e) yes

theorem Correct.accepted {l : Layouts} {build : Builder} {w : Payload}
    (h : Correct l) (g : Reflects l build) (ok : verifyWith build w = true) :
    AnalyticInput :=
  h.from_bytes g ((success_iff build).mpr ⟨w,ok⟩)

#print axioms count
#print axioms same
#print axioms share
#print axioms low
#print axioms Correct.complete
#print axioms Correct.accepted
end Erdos1020.Stamp.Atlas
