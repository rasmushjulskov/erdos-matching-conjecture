import Erdos1020General.RankGoal

/-! The remaining large-region target uses the ordinary exterior mass and the two bounds in the near region. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}


structure Scene (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) : Prop where
  hm : 96 ≤ m
  f : Frame m r M T
  o : OnLine (m+1) r G H
  ls : LSStatement m r
  e : eMin (m+1) r ≤ excess r G H
  small : excess r G H ≤ eMin (m+1) r+1/10
  marks : 13/50 < mass m r G H T
  base : floorV (m+1) r ≤ energy m r G H
  lo : 17/20*(coordinates (m+1) r G H).vStar ≤ energy m r G H
  hi : energy m r G H ≤ 11/10*(coordinates (m+1) r G H).vStar

def Goal : Prop := ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Scene m r M T G H → False

theorem excluded (ext : Outer.Goal) (h : Goal) (hm : 96 ≤ m) {u : Setup n m r}
    (a : Admissible u .large) : False := by
  obtain ⟨le,small,lo,hi⟩ := a.region.1
  have t := Low.mass_bound ext hm a.frame a.exterior a.loss a.previous.rows a.previous.ranks le small
  exact h ⟨hm,a.frame,a.loss.toOnLine,a.previous.rows,le,small,t,a.window.lower,lo,hi⟩

#print axioms Scene
#print axioms excluded
end Erdos1020.Slice.Traces.Peak
