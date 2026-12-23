import Erdos1020General.Outer33Guard

/-! The small exterior window, for ranks from 5 onward, becomes a bounded interval of masses. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From33
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def Goal : Prop := ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    33 ≤ m → 5 ≤ r → Frame m r M T → OnLine (m+1) r G H →
    LSStatement m r → LSStatement (m+1) (r-1) → Guards m r →
    eMin (m+1) r ≤ excess r G H → excess r G H ≤ eMin (m+1) r+1/10 →
    1/25 < mass m r G H T → mass m r G H T ≤ 1401/10000 → False

theorem exterior (h : Goal) (hm : 33 ≤ m) (h5 : 5 ≤ r) (p : Frame m r M T)
    (ht : T = ext n (m+1)) (o : Obstruction (m+1) r G H)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    7/50 < exteriorAverage (m+1) r G H := by
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ T := by
    rw [ht]
    exact ⟨X,hx,fun a b => mem_filter.mpr ⟨mem_univ _,off a b⟩⟩
  have w := (p.exterior_gap o.toOnLine hit (by omega) ls lt).1
  apply lt_of_not_ge
  intro b
  apply h hm h5 p o.toOnLine ls lt (guards (by omega) p.hr) l u w
  refine (compare (c := 7/50) p o.toPair hm ?_).trans (by norm_num)
  rw [ht]
  exact b

theorem small (h : Goal) (hm : 33 ≤ m) (h5 : 5 ≤ r) {u : Setup n m r} (a : Admissible u .small) :
    False := by
  obtain ⟨near,_,top⟩ := a.region
  have t := exterior h hm h5 a.frame a.exterior a.loss a.previous.rows a.previous.ranks near.1 near.2.1
  exact t.not_ge top

#print axioms exterior
#print axioms small
end Erdos1020.Slice.Traces.Outer.Test.From33
