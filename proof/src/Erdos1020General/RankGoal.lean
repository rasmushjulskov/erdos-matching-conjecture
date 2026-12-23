import Erdos1020General.OuterGate

/-! A low obstruction after the exterior comparison. No third predecessor is needed here. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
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
  lo : floorV (m+1) r ≤ energy m r G H
  hi : energy m r G H ≤ 17/20*(coordinates (m+1) r G H).vStar

def Goal : Prop := ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Scene m r M T G H → False

theorem mass_bound (ext : Outer.Goal) (hm : 96 ≤ m) (p : Frame m r M T)
    (ht : T = Slice.ext n (m+1)) (o : Obstruction (m+1) r G H)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    13/50 < mass m r G H T := by
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ T := by
    rw [ht]
    exact ⟨X,hx,fun a b => mem_filter.mpr ⟨mem_univ _,off a b⟩⟩
  have w := (p.exterior_gap o.toOnLine hit (by omega) ls lt).1
  apply lt_of_not_ge
  intro b
  exact ext hm p o.toOnLine ls lt (Outer.guards (by omega) p.hr) l u w (b.trans (by norm_num))

theorem excluded (ext : Outer.Goal) (h : Goal) (hm : 96 ≤ m) {u : Setup n m r}
    (a : Admissible u .low) : False := by
  obtain ⟨le,small,lo,hi⟩ := a.region
  have t := mass_bound ext hm a.frame a.exterior a.loss a.previous.rows a.previous.ranks le small
  exact h ⟨hm,a.frame,a.loss.toOnLine,a.previous.rows,le,small,t,lo,hi⟩

#print axioms Scene
#print axioms mass_bound
#print axioms excluded
end Erdos1020.Slice.Traces.Low
