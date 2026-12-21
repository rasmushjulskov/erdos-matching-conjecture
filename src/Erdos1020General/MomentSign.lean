import Erdos1020General.MomentShapes

/-! Separate the row inequalities from the polynomial sign calculation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains Certificate
variable {z : Region}

abbrev ArrayAt (m : ℕ) (z : Region) := Fin (height (m+1) z) → Fin (width z) → ℝ

/-- This predicate has no reference to the polynomial factors.
It states just the equalities and positive semidefinite inequalities. -/
def RowLaws (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ u : Setup ((m+1)*r-1) m r, Admissible u z →
    Feasible 6 (shapes (m+1) z) (scores a (assignment u z))

/-- The arithmetic data are independent of the family. The prefix of six
equality multipliers is unrestricted. All other multipliers have factors. -/
structure SignData (m r : ℕ) (z : Region) (a : ArrayAt m z) where
  R : ℕ
  S : ℕ
  T : ℕ
  x : Fin R → ℝ
  y : Fin S → ℝ
  t : Fin T → ℝ
  mult : Option (Fin R) → Option (Fin S) → Option (Fin T)
  w : Fin (height (m+1) z) → Coeff (Fin R)
  A : Fin (height (m+1) z) → Fin (width z) → Coeff (Fin S)
  eps : ArrayAt m z
  hx : ∀ i, |x i| ≤ 1
  ht : ∀ i, |t i| ≤ 1
  hm : compatible mult x y t
  ha : ∀ i j, |a i j - (A i j).val y| ≤ eps i j
  factors : Factored (readAt fun i => (w i).val x) 6 (shapes (m+1) z)
  caps : CheckedCaps m r z
  test : accepted (constIdx z) (varIdx z) (Floor (m+1) r z) (majorant (m+1) r z) w A eps mult

theorem SignData.refute {a : ArrayAt m z} (d : SignData m r z a)
    (h : RowLaws m r z a) {u : Setup ((m+1)*r-1) m r} (t : Admissible u z) : False :=
  Certificate.sound (separate z) (special u z).1 t.floor (absolute t.toMeets)
    d.hx d.ht d.hm d.ha d.test (factor_value (rows _ z) (h u t) d.factors)

def Signed (z : Region) (k r : ℕ) : Prop :=
  ∃ a : ArrayAt (k-1) z, RowLaws (k-1) r z a ∧ Nonempty (SignData (k-1) r z a)

theorem Signed.excludes (h : Signed z (m+1) r) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (prev : Previous m r) (pop : n = (m+1)*r-1) (o : Obstruction (m+1) r G H) :
    ¬ InRegion (m+1) r (coordinates (m+1) r G H) z := by
  subst n
  intro v
  obtain ⟨a,e,⟨d⟩⟩ := h
  obtain ⟨u,hu,_,_⟩ := realize hm hr rfl prev o v d.caps
  exact d.refute e hu

/-- Both atlases use the same seven systems. -/
structure Packet : Prop where
  main : ∀ z, Claims (Signed z) (plan z)
  three : ∀ z, ThreeClaims (Signed z 3) (Domains.tri z)

theorem Packet.all (w : Packet) (k r : ℕ) (hk : 3 ≤ k) (hr : 3 ≤ r) (z : Region) :
    Signed z k r := by
  rcases hk.eq_or_lt with rfl|u
  · exact tri_complete (P := fun t => Signed t 3) w.three z r hr
  exact Domains.complete (P := Signed) w.main z k r u hr

theorem Packet.no_loss (w : Packet) (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Previous m r) :
    Excludes (m+1) r := by
  intro G H o
  obtain ⟨z,hz⟩ := (in_window hm hr rfl o s).some
  exact (w.all _ _ (by omega) hr z).excludes hm hr s rfl o hz

theorem Packet.base (w : Packet) (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    have ex := w.no_loss le_rfl (show 3 ≤ r+1 by omega) (Previous.pair (by omega) ih)
    exact ((excludes_iff u v).mp ex).chord u v

theorem Packet.conclusion (w : Packet) : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact w.no_loss le_rfl hr (Previous.pair hr (w.base _ (by omega)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact w.no_loss (by omega) hr (Previous.major (by omega) smaller)

theorem Packet.sizes (w : Packet) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  w.conclusion.sizes n r k hr hk

theorem Packet.equality (w : Packet) {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  w.conclusion.equality hk hr pop

#print axioms SignData.refute
#print axioms Signed.excludes
#print axioms Packet.no_loss
#print axioms Packet.conclusion
#print axioms Packet.sizes
#print axioms Packet.equality
end Erdos1020.Slice.Traces.Moments
