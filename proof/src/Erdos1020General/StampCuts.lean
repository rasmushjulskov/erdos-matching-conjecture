import Erdos1020General.StampTrim

/-! Conditional input choices for a mix of analytic and numerical proofs.
All cutoffs here appear under explicit premises. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket
variable {m r b j n : ℕ} {p : Spot} {z : Region}

def beyond (m r : ℕ) : Band := ⟨m,r,none⟩
def between (m r j : ℕ) : Band := ⟨m,r,some j⟩

def uniform (b : ℕ) : Chart := fun _ => [beyond b 3]

def tilt : List Band := [beyond 320 13, beyond 256 15, beyond 224 18, beyond 192 24]

def localBands : Chart
  | .low => [beyond 320 12,beyond 256 13,beyond 228 14,beyond 192 16,beyond 128 64]
  | .middle => between 180 3 3 :: between 265 4 4 :: tilt
  | .far => between 96 3 3 :: tilt
  | .small => [between 72 3 3,beyond 48 4]
  | .medium => [between 99 3 3,between 192 4 4,between 224 5 5,
      between 316 6 6,beyond 256 9]
  | _ => []

def paper : Chart := fun z => beyond 384 3 :: localBands z

def replaceFar (ds : List Band) : Chart := fun z =>
  match z with
  | .far => ds
  | _ => paper z

def far16 := replaceFar [beyond 16 3]
def far8 := replaceFar [beyond 8 3]

def sectionBands :=
  [between 4 3 6, between 5 3 8, between 6 3 15, between 7 3 48, beyond 8 3]

def sections := replaceFar sectionBands

noncomputable section

def Induction (b : ℕ) :=
  ∀ {m r : ℕ}, 2 ≤ m → 3 ≤ r → b ≤ m → Previous m r → Excludes (m+1) r

theorem uniform_ok (h : Induction b) : Proven (uniform b) := by
  intro z _ d hd m r hm hr e u f
  obtain rfl := List.mem_singleton.mp hd
  exact h hm hr e.1 f.previous _ _ f.loss

theorem paper_ok (h : Induction 384) (f : Proven localBands) : Proven paper := by
  intro z hz d hd
  rcases List.mem_cons.mp hd with e|e
  · exact uniform_ok h z hz d (List.mem_singleton.mpr e)
  exact f z hz d e

/-- Only the extra far argument is needed on top of the other five regions. -/
def FarProof (ds : List Band) :=
  ∀ d ∈ ds, ∀ {m r}, 2 ≤ m → 3 ≤ r → Band.contains d m r →
    ∀ u : Setup ((m+1)*r-1) m r, ¬ Admissible u .far

theorem replace_ok {ds : List Band}
    (h : ∀ z, z ≠ Region.high → z ≠ Region.far → ∀ d ∈ paper z,
      ∀ {m r}, 2 ≤ m → 3 ≤ r → Band.contains d m r →
        ∀ u : Setup ((m+1)*r-1) m r, ¬ Admissible u z)
    (f : FarProof ds) : Proven (replaceFar ds) := by
  intro z hz
  cases z with
  | far => exact f
  | _ => exact h _ hz (by simp)

def Signs (c : Chart) (l : Atlas.Layouts) :=
  ∀ z, z ≠ Region.high → ∀ p ∈ pieces c z,
    ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r →
      Strict m r z (l (Atlas.root p.area z) z)

theorem signs {c : Chart} {l : Atlas.Layouts} (a : Atlas.Correct l) (s : Signs c l) :
    Tests c := by
  intro z hz p hp
  exact Aligned.done (a.aligned p.area hz) (s z hz p hp)

theorem answer {c : Chart} {l : Atlas.Layouts} (h : Proven c)
    (a : Atlas.Correct l) (s : Signs c l) : Problem :=
  problem h (signs a s)

end

#print axioms uniform_ok
#print axioms paper_ok
#print axioms replace_ok
#print axioms signs
#print axioms answer
end Erdos1020.Stamp.Trim
