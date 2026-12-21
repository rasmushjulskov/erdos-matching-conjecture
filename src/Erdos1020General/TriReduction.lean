import Erdos1020General.TriSwing
import Erdos1020General.TriAtlas
import Erdos1020General.OppositeEnergy
import Erdos1020General.TraceComplete

/-! One induction from graphs and complementary pairs. The only
inputs are the exclusions on the two lists of moment domains. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
open Domains Traces
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem three_exterior (hr : 3 ≤ r) (pop : n = 3*r-1) (o : Obstruction 3 r G H) :
    1/25 < exteriorAverage 3 r G H ∧ 1/30 < mass 2 r G H (ext n 3) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have f := initial (by decide : 2 ≤ 2) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  exact f.pair_gap o.toOnLine ⟨X,hx,fun i hi => mem_filter.mpr ⟨mem_univ _,off i hi⟩⟩

theorem three_window (hr : 3 ≤ r) (pop : n = 3*r-1) (o : Obstruction 3 r G H) :
    Window 3 r (coordinates 3 r G H) := by
  obtain ⟨lo,cap,_,v,w,_⟩ := Ordered.density_energy o hr pop
  have pi := (three_exterior hr pop o).1
  have le : 3/100 ≤ exteriorAverage 3 r G H := by linarith only [pi]
  exact ⟨lo,cap,v,w,le,(o.exterior_range le_rfl hr).2⟩

def ThreeFree (z : Region) (r : ℕ) : Prop :=
  3 ≤ r → LSStatement 3 (r-1) →
    ∀ (G : Family (3*r-1)) (H : Row (3*r-1) → ℝ), Obstruction 3 r G H →
      ¬ InRegion 3 r (coordinates 3 r G H) z

def ThreePieces : Prop := ∀ z, ThreeClaims (ThreeFree z) (tri z)

theorem covered_three (h : ThreePieces) (r : ℕ) (hr : 3 ≤ r)
    (lt : LSStatement 3 (r-1)) : Excludes 3 r := by
  intro G H o
  obtain ⟨z,hz⟩ := (three_window hr rfl o).some
  exact tri_complete (P := ThreeFree) h z r hr hr lt G H o hz

theorem ThreePieces.chord (h : ThreePieces) (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    exact ((excludes_iff u v).mp (covered_three h _ (by omega) ih)).chord u v

theorem reduction_all (triples : ThreePieces) (pieces : PieceInputs) : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact covered_three triples r hr (triples.chord _ (by omega))
  exact covered windows_certified pieces k r hi hr smaller

theorem sizes_from_pieces (triples : ThreePieces) (pieces : PieceInputs)
    (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (reduction_all triples pieces).sizes n r k hr hk

theorem equality_from_pieces (triples : ThreePieces) (pieces : PieceInputs)
    {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  (reduction_all triples pieces).equality hk hr pop

#print axioms three_window
#print axioms ThreePieces.chord
#print axioms reduction_all
#print axioms sizes_from_pieces
#print axioms equality_from_pieces
end Erdos1020.Slice
