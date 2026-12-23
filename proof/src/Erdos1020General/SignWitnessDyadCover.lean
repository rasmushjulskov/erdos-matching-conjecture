import Erdos1020General.SignWitnessDyadData

/-! A finite alternative to evaluating every hash-based suggestion in
Dyad.setup. One checked layout and one schedule per area suffice. A
rectangle which contains no integer parameters needs no byte array. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Domains Traces Traces.Moments
open EMC EMC.Spec
noncomputable section

/-- Only legal integer parameters count in this definition. -/
def Needed (p : Spot) := ∃ m r, 2 ≤ m ∧ 3 ≤ r ∧ Applies p m r

theorem between25 (x : Span) : ¬ Needed (.corner x ⟨5,128,23,576⟩) := by
  rintro ⟨m,r,_,_,_,_,_,h⟩
  change 5*r ≤ 128 ∧ 576 ≤ 23*r at h
  omega

theorem between28 (x : Span) : ¬ Needed (.corner x ⟨5,144,41,1152⟩) := by
  rintro ⟨m,r,_,_,_,_,_,h⟩
  change 5*r ≤ 144 ∧ 1152 ≤ 41*r at h
  omega

def Supplied (z : Region) (a : Wire.Area) :=
  ∃ T : Erdos1020.Dyad.Table, Matches a z T ∧ Regrouped a z T.layout ∧
    ∀ p ∈ group z a, Needed p → ∃ bytes, (T.read p bytes).passes = true

def Complete := ∀ z, z ≠ Region.high → ∀ a, Supplied z a

namespace Complete
variable {m r : ℕ} (all : Complete)
include all

theorem signed {z : Region} (hz : z ≠ .high) (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Signed z (m+1) r := by
  obtain ⟨p,hp,e⟩ := Erdos1020.Dyad.cover z hm hr
  obtain ⟨T,matchT,link,read⟩ := all z hz p.area
  have mem : p ∈ group z p.area := List.mem_filter.mpr ⟨hp,by simp⟩
  obtain ⟨b,ok⟩ := read p mem ⟨m,r,hm,hr,e⟩
  have neg := matchT.sign (input_law hm hr e) ok
  rw [e.area] at link
  refine ⟨layoutArray m r z T.layout,?_,neg.data hr matchT.columns⟩
  intro u h
  exact False.elim (neg.excludes hm hr link h)

theorem no_loss (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Previous m r) :
    Excludes (m+1) r := by
  intro G H o
  obtain ⟨z,hz⟩ := (in_window hm hr rfl o s).some
  by_cases high : z = .high
  · subst z
    exact (Pencil.below_high (initial hm hr rfl) o.toOnLine s.rows).not_ge hz.2.2.1
  exact (all.signed high hm hr).excludes hm hr s rfl o hz

theorem base (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have ex := all.no_loss le_rfl (show 3 ≤ r+1 by omega) (Previous.pair (by omega) ih)
    have a : 2 ≤ 3 := by decide
    have e : 2 ≤ r+1 := by omega
    exact ((excludes_iff a e).mp ex).chord a e

theorem analytic : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact all.no_loss le_rfl hr (Previous.pair hr (all.base _ (by omega)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact all.no_loss (by omega) hr (Previous.major (by omega) smaller)

theorem erdos_1020 (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    EMCStatement r k := all.analytic.matching r k hr hk

theorem sizes (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  all.analytic.sizes n r k hr hk

theorem equality {n k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  all.analytic.equality hk hr pop

end Complete
end

#print axioms between25
#print axioms between28
#print axioms Complete.signed
#print axioms Complete.analytic
#print axioms Complete.erdos_1020
#print axioms Complete.sizes
#print axioms Complete.equality
end Erdos1020.Slice.SignWitness.Replay
