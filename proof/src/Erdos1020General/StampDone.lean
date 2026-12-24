import Erdos1020General.StampGridEnd
import Erdos1020General.PocketShort

/-! Mix the symbolic certificate with single-site signs. Only the universal
bound on a real box is required. The order used to enumerate that box can
be chosen independently for each piece. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Erdos1020.Dyad

variable {m r : ℕ} {a : Wire.Area} {z : Region} {t : Layout} {p : Spot}

noncomputable section

def Strict (m r : ℕ) (z : Region) (t : Layout) : Prop :=
  ∃ w : Fin (height (m+1) z) → ℝ,
  Slice.Certificate.Factored (Slice.Certificate.readAt w) 6 (shapes (m+1) z) ∧
  ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area m r) z : ℝ) ≤ y 4 →
  (∀ j < width z, |y j| ≤ (Score.get (costs (Wire.area m r) z) j : ℝ)) →
  weighted y (gathered (Symbolic.target (exactInputs m r))
    (reversed Gate.bank) t (Slice.Certificate.readAt w)) < 0

theorem Aligned.excludes (b : Aligned (Wire.area m r) z t)
    (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Strict m r z t)
    {u : Setup ((m+1)*r-1) m r} (h : Admissible u z) : False := by
  obtain ⟨w,fac,neg⟩ := s
  exact (b.nonnegative hm hr h _ fac).not_gt
    (neg _ (constant_one u z) (lower_variance h) (charge_bound h))

theorem Aligned.done (b : Aligned p.area z t)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r z t) :
    Pocket.Done z p := by
  intro m r hm hr e u h
  rw [(input_law hm hr e).1] at b
  exact b.excludes hm hr (s hm hr e) h

def Recipe (a : Wire.Area) (z : Region) (t : Layout) (T : Table) :=
  ∃ c, compile (reversed Gate.bank) t.palette = some c ∧
    T = ⟨t,c,panels a z,denominator a z,costs a z⟩

theorem Aligned.bytes {T : Table} {v : ByteArray} (b : Aligned p.area z t)
    (cols : t.cols.size = width z) (q : Recipe p.area z t T)
    (ok : (T.read p v).passes = true) : Pocket.Done z p := by
  intro m r hm hr e u h
  obtain ⟨a,site,cover⟩ := input_law hm hr e
  rw [a] at b q
  obtain ⟨c,q,rfl⟩ := q
  unfold Table.read at ok
  split at ok
  · simp only [Table.score,Spot.score] at ok
    split at ok
    · rename_i room
      exact b.reject hm hr h cols q cover _ (d := p.factors) (of_decide_eq_true room) ok
    contradiction
  contradiction

namespace GridLow

def included (a : Wire.Area) : Bool :=
  match a with
  | .grid | .x | .y => true
  | _ => false

theorem applies (e : included a = true) : Aligned a .low GridLow.t := by
  cases a
  · contradiction
  · exact aligned
  · exact alignedX
  · exact alignedY
  · contradiction

theorem done (e : included p.area = true)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r .low GridLow.t) :
    Pocket.Done .low p :=
  Aligned.done (applies e) s

theorem bytes {T : Table} {v : ByteArray} (e : included p.area = true)
    (q : Recipe p.area .low GridLow.t T) (ok : (T.read p v).passes = true) :
    Pocket.Done .low p :=
  Aligned.bytes (applies e) width_ok q ok

theorem count :
    ((roster .low).filter fun p => included p.area).length = 774 := by decide +kernel

end GridLow
end

#print axioms Aligned.excludes
#print axioms Aligned.done
#print axioms Aligned.bytes
#print axioms GridLow.applies
#print axioms GridLow.done
#print axioms GridLow.bytes
#print axioms GridLow.count
end Erdos1020.Stamp
