import Erdos1020General.StampWithout
import Erdos1020General.LowLineStrips

/-! The positions of the issued queue on any set of finished lines of the low
region. `ms` lists the matching parameters and `rs` the ranks of these lines. -/

namespace Erdos1020.LowLine
open Erdos1020.Domains Slice.Traces.Moments Dyad Stamp.Dispatch Stamp.Dispatch.Link
variable {l : Stamp.Atlas.Layouts} {ms rs : List ℕ}

/-- The pieces of the low region on one of the lines. -/
def onLines (ms rs : List ℕ) : Region → Spot → Bool
  | .low, p => ms.any (fun m => Row.holds m p) || rs.any (fun r => Column.holds r p)
  | _, _ => false

theorem lines_empty (a : ∀ m ∈ ms, Row m) (b : ∀ r ∈ rs, Column r) : Empty (onLines ms rs) := by
  intro z p h
  cases z <;> simp only [onLines,Bool.or_eq_true,List.any_eq_true,Bool.false_eq_true] at h
  obtain ⟨m,k,e⟩ | ⟨r,k,e⟩ := h
  · exact (a m k).done e
  · exact (b r k).done e

def sameSpan (x y : Span) : Bool :=
  Nat.beq x.a y.a && Nat.beq x.b y.b && Nat.beq x.c y.c && Nat.beq x.d y.d

theorem sameSpan_ok {x y : Span} (h : sameSpan x y = true) : x = y := by
  cases x; cases y
  simp only [sameSpan,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h; rfl

def sameSpot : Spot → Spot → Bool
  | .fixed m r, .fixed m' r' => Nat.beq m m' && Nat.beq r r'
  | .horizontal r x, .horizontal r' x' => Nat.beq r r' && sameSpan x x'
  | .vertical m y, .vertical m' y' => Nat.beq m m' && sameSpan y y'
  | .corner x y, .corner x' y' => sameSpan x x' && sameSpan y y'
  | _, _ => false

theorem sameSpot_ok {p q : Spot} (h : sameSpot p q = true) : p = q := by
  cases p <;> cases q <;> simp only [sameSpot,Bool.and_eq_true,Nat.beq_eq,Bool.false_eq_true] at h
  · rw [h.1,h.2]
  · rw [h.1,sameSpan_ok h.2]
  · rw [h.1,sameSpan_ok h.2]
  · rw [sameSpan_ok h.1,sameSpan_ok h.2]

/-- The queue issues the low region, the piece and the digest at the listed position. -/
def listed (q : ℕ × Spot × ℕ) : Bool :=
  (match (issued q.1).region with | .low => true | _ => false) &&
    sameSpot (issued q.1).spot q.2.1 && Nat.beq (issued q.1).digest q.2.2

theorem listed_ok {q : ℕ × Spot × ℕ} (h : listed q = true) :
    (issued q.1).region = .low ∧ (issued q.1).spot = q.2.1 ∧ (issued q.1).digest = q.2.2 := by
  simp only [listed,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  refine ⟨?_,sameSpot_ok b,Nat.eq_of_beq_eq_true c⟩
  split at a
  · assumption
  · exact absurd a Bool.false_ne_true

/-- A listed position whose piece is on a line holds no admissible state. -/
theorem position (e : Empty (onLines ms rs)) {i : ℕ} (h : selected (onLines ms rs) i = true) :
    Pocket.Done (issued i).region (issued i).spot := e _ _ h

/-- The matching theorem without the signs on the lines. -/
theorem assembled (a : ∀ m ∈ ms, Row m) (b : ∀ r ∈ rs, Column r) (c : Stamp.Atlas.Correct l)
    (h : Stamp.Credits.Proofs) (s : Signed l issued (without (onLines ms rs) (kept .full issued))) :
    Slice.AnalyticInput := assembled_without (lines_empty a b) c h s

#print axioms lines_empty
#print axioms assembled
end Erdos1020.LowLine
