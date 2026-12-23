import Erdos1020General.MidExtent
import Erdos1020General.Outer48Report

/-! The exterior theorem as an interval of masses. The cutoff and the rank
range are explicit. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {κ i j n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

/-- Cutoffs at which the exterior average .26 gives the mass cap .26004. -/
def Admits (κ i : ℕ) : Prop := (49 ≤ κ ∧ 5 ≤ i) ∨ 54 ≤ κ

instance : Decidable (Admits κ i) := inferInstanceAs (Decidable (_ ∨ _))

theorem fail_low (hm : 49 ≤ m) (hr : 5 ≤ r) : lowerFail m r ≤ 207/500 := by
  refine (high_any (κ := 49) (i := 5) (by decide) hm (by decide) hr).trans ?_
  have h := (weak (finite 49 5) (exact 207 500)).sound (by decide +kernel)
  refine h.trans_eq ?_
  change ((207:ℕ):ℝ)/((500:ℕ):ℝ) = _
  norm_num

/-- The two avoidance weights differ by a small part of the failure weight. -/
theorem near (hk : Admits κ i) (km : κ ≤ m) (hi : 3 ≤ i) (ir : i ≤ r) :
    lowWeight m (r-1)-lowerFail (m+1) r ≤ 1/6600*(1-lowWeight m (r-1)) := by
  have hr := hi.trans ir
  have mm : 49 ≤ m := by rcases hk with ⟨a,_⟩|a <;> omega
  have f := beta_le (by omega : 4 ≤ m) hr
  have r0 := ratio_le (by omega : 2 ≤ m) hr
  have pos : 0 < lowerFail (m+1) r := lower_pos (by omega) (by omega)
  rcases hk with ⟨a,a'⟩|a
  · have c := fail_low (by omega : 49 ≤ m+1) (a'.trans ir)
    have b := fail_low mm (a'.trans ir)
    have e : (49:ℝ) ≤ m := by exact_mod_cast mm
    have bound : 1/(2*(m:ℝ)*(m-1)-1) ≤ 1/4703 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith only [sq_nonneg ((m:ℝ)-49),e]
    have z := r0.trans bound
    rw [sub_le_iff_le_add,div_le_iff₀ pos] at z
    linarith only [c,b,f,z]
  · have c := lower_cap (by omega : 15 ≤ m+1) hr
    have b := lower_cap (by omega : 15 ≤ m) hr
    have e : (54:ℝ) ≤ m := by exact_mod_cast a.trans km
    have bound : 1/(2*(m:ℝ)*(m-1)-1) ≤ 1/5723 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith only [sq_nonneg ((m:ℝ)-54),e]
    have z := r0.trans bound
    rw [sub_le_iff_le_add,div_le_iff₀ pos] at z
    linarith only [c,b,f,z]

theorem weigh (p : Frame m r M T) (o : Pair (m+1) r G H) (hk : Admits κ i) (km : κ ≤ m)
    (hi : 3 ≤ i) (ir : i ≤ r) {c : ℝ}
    (bound : Score m (r-1) (avg (layer r T) (ind G)) (avg (layer (r-1) T) H) ≤ c) :
    mass m r G H T ≤ 6601/6600*c := by
  have hr := p.hr
  have t := p.room
  have u := p.lower_mean o
  have z := near hk km hi ir
  have g := mul_le_mul_of_nonneg_right z (sub_nonneg.mpr u)
  have f := (avg_range (S := layer (r-1) T) fun X _ => o.range X).1
  rw [gain_mean (by omega)]
  rw [Score,upWeight] at bound
  linarith only [g,f,bound]

/-- No near-line pair has its mass in the interval, from `κ` marks on at ranks `i` to `j`. -/
def Goal (κ i j : ℕ) : Prop :=
  ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    κ ≤ m → Cuts i j r → Frame m r M T → OnLine (m+1) r G H →
    LSStatement m r → LSStatement (m+1) (r-1) → Guards m r →
    eMin (m+1) r ≤ excess r G H → excess r G H ≤ eMin (m+1) r+1/10 →
    1/25 < mass m r G H T → mass m r G H T ≤ 13002/50000 → False

theorem exterior (h : Goal κ i j) (hk : Admits κ i) (hi : 3 ≤ i) (hm : κ ≤ m)
    (c : Cuts i j r) (p : Frame m r M T)
    (ht : T = ext n (m+1)) (o : Obstruction (m+1) r G H)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    13/50 < exteriorAverage (m+1) r G H := by
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ T := by
    rw [ht]
    exact ⟨X,hx,fun a b => mem_filter.mpr ⟨mem_univ _,off a b⟩⟩
  have mm : 15 ≤ m := by rcases hk with ⟨a,_⟩|a <;> omega
  have w := (p.exterior_gap o.toOnLine hit (by omega) ls lt).1
  apply lt_of_not_ge
  intro b
  apply h hm c p o.toOnLine ls lt (guards mm p.hr) l u w
  refine (weigh (c := 13/50) p o.toPair hk hm hi c.1 ?_).trans (by norm_num)
  rw [ht]
  exact b

/-- No admissible family lies in the medium region at these ranks. -/
theorem medium (h : Goal κ i j) (hk : Admits κ i) (hi : 3 ≤ i) (hm : κ ≤ m)
    (c : Cuts i j r) {u : Setup n m r} (a : Admissible u .medium) : False := by
  obtain ⟨near,_,top⟩ := a.region
  exact (exterior h hk hi hm c a.frame a.exterior a.loss a.previous.rows
    a.previous.ranks near.1 near.2.1).not_ge top

theorem small (h : Goal κ i j) (hk : Admits κ i) (hi : 3 ≤ i) (hm : κ ≤ m)
    (c : Cuts i j r) {u : Setup n m r} (a : Admissible u .small) : False := by
  obtain ⟨near,_,top⟩ := a.region
  exact (exterior h hk hi hm c a.frame a.exterior a.loss a.previous.rows
    a.previous.ranks near.1 near.2.1).not_ge (le_trans top (by norm_num))

#print axioms fail_low
#print axioms near
#print axioms weigh
#print axioms exterior
#print axioms medium
#print axioms small
end Erdos1020.Slice.Traces.Outer.Test.Mid
