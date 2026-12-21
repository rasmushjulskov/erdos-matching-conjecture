import Erdos1020General.SectionBlend

/-! The polarized cost is separately affine in the gap and both copies of
the last degree. The two remaining affine prices also use only endpoint checks. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

open Factors

theorem Flat.opposite {f : ℝ → ℝ} (h : Flat f) : Flat (fun x => -f x) := by
  intro x y t
  dsimp only
  rw [h]
  ring

local macro "affine_cost" : tactic =>
  `(tactic| repeat' first
    | exact Flat.ident
    | exact Flat.const _
    | apply Flat.opposite
    | apply Flat.add
    | apply Flat.sub
    | apply Flat.left
    | apply Flat.right
    | apply Flat.div)

theorem flat_q (a : Factors ℝ) : Flat a.q := by
  unfold q
  affine_cost

theorem flat_pi (a : Factors ℝ) : Flat a.pi := by
  unfold pi
  affine_cost

theorem flat_top (a : Factors ℝ) (v : Advice ℝ) : Flat (a.top v) := by
  unfold Factors.top Factors.mu Factors.base Factors.pi Factors.q
  affine_cost

theorem flat_first (a : Factors ℝ) (v : Advice ℝ) (e j : ℝ) :
    Flat (fun i => a.polar v e i j) := by
  unfold Factors.polar Factors.sideCost Factors.crossFloor Factors.energyLoss Factors.hbar
  dsimp only
  affine_cost

theorem flat_second (a : Factors ℝ) (v : Advice ℝ) (e i : ℝ) :
    Flat (a.polar v e i) := by
  unfold Factors.polar Factors.sideCost Factors.crossFloor Factors.energyLoss Factors.hbar
  dsimp only
  affine_cost

theorem flat_gap (a : Factors ℝ) (v : Advice ℝ) (i j : ℝ) :
    Flat (fun e => a.polar v e i j) := by
  unfold Factors.polar Factors.sideCost Factors.crossFloor Factors.energyLoss
    Factors.base Factors.pi Factors.q
  dsimp only
  affine_cost

theorem flat_line (a : Factors ℝ) (v : Advice ℝ) : Flat (a.lineMargin v) := by
  unfold lineMargin Factors.price Factors.top Factors.mu Factors.base Factors.pi Factors.q
  dsimp only
  affine_cost

theorem flat_dist (a : Factors ℝ) (v : Advice ℝ) : Flat (a.distMargin v) := by
  unfold distMargin Factors.top Factors.mu Factors.base Factors.pi Factors.q
  affine_cost

theorem Test.diag (u : Test a v) {e i : ℝ} (l : a.start ≤ e) (h : e ≤ 1)
    (j : 0 ≤ i) (k : i ≤ 1) : 0 < a.polar v e i i :=
  (flat_gap a v i i).positive l h
    (diagonal (flat_second _ _ _) (flat_first _ _ _) u.beginLow j k)
    (diagonal (flat_second _ _ _) (flat_first _ _ _) u.endLow j k)

theorem Test.below (u : Test a v) {e : ℝ} (h : e ≤ 1) (t : 0 < a.top v e) :
    e < cut := by
  by_contra! p
  exact ((flat_top a v).negative p h u.beginTop u.endTop).not_ge t.le

theorem Test.line (u : Test a v) {e : ℝ} (l : a.start ≤ e) (h : e ≤ cut) :
    0 < a.lineMargin v e :=
  (flat_line a v).positive l h u.beginPrice.1 u.endPrice.1

theorem Test.distance (u : Test a v) {e : ℝ} (l : a.start ≤ e) (h : e ≤ cut) :
    0 < a.distMargin v e :=
  (flat_dist a v).positive l h u.beginPrice.2.1 u.endPrice.2.1

#print axioms Test.diag
#print axioms Test.below
#print axioms Test.line
#print axioms Test.distance
end
end Erdos1020.Slice.Ordered.Sections
