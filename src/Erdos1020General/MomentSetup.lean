import Erdos1020General.TriReduction
import Erdos1020General.MomentOrder
import Erdos1020General.MarkMatrix

/-! A counterexample in any region gives a bounded assignment in the stored column order. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {z : Region} {k : ℕ}

structure Previous (m r : ℕ) : Prop where
  rows : LSStatement m r
  ranks : LSStatement (m+1) (r-1)
  both : LSStatement m (r-1)

theorem Previous.smaller (s : Previous m r) : Smaller (m+1) r :=
  fun _ => ⟨s.rows,s.ranks,s.both⟩

theorem Previous.major (hm : 3 ≤ m) (s : Smaller (m+1) r) : Previous m r :=
  ⟨(s (by omega)).1,(s (by omega)).2.1,(s (by omega)).2.2⟩

theorem Previous.pair (hr : 3 ≤ r) (s : LSStatement 3 (r-1)) : Previous 2 r :=
  ⟨LS3Hall.ls_two _ (by omega),s,LS3Hall.ls_two _ (by omega)⟩

def Floor (k r : ℕ) : Region → ℝ
  | .low => floorV k r
  | _ => 1/1000

def baseRate : Region → ℝ
  | .medium => 7/50
  | .large => 13/50
  | _ => 3/100

theorem base_rate (z : Region) : 0 < baseRate z ∧ baseRate z < 1 := by
  cases z <;> norm_num [baseRate]

theorem endpoints {x : Coordinates} (w : Window k r x) (t : InRegion k r x z) :
    Floor k r z ≤ x.v ∧ baseRate z ≤ x.pi := by
  have a : 1/1000 ≤ x.v := le_trans (by unfold floorV; split <;> norm_num) w.lower
  cases z with
  | low => exact ⟨w.lower,w.small⟩
  | medium | large => exact ⟨a,t.2.1⟩
  | high | far | middle | small => exact ⟨a,w.small⟩

def CheckedCaps (m r : ℕ) (z : Region) : Prop :=
  4 ≤ m → Sharpen ((m+1)*r-1) m r z (values (m+1) r z).cap (values (m+1) r z).variance

def SelectorConditions (u : Setup n m r) (z : Region) :=
  let v := u.refusal
  let t := r-1
  let b := lowWeight m t
  let a := refusalCap m t 1 u.M u.T u.last u.G u.H
  let j := refusalCap m t 2 u.M u.T u.last u.G u.H
  0 ≤ v ∧ v ≤ a ∧ slope m*v ≤ b ∧
    Positive (refusalMatrix j v (b-slope m*v) (markCost m (baseRate z)))

structure Admissible (u : Setup n m r) (z : Region) : Prop extends Meets u z where
  previous : Previous m r
  exterior : u.T = ext n (m+1)
  loss : Obstruction (m+1) r u.G u.H
  window : Window (m+1) r (coordinates (m+1) r u.G u.H)
  region : InRegion (m+1) r (coordinates (m+1) r u.G u.H) z
  selector : SelectorConditions u z

theorem selector_chosen (p : Frame m r M T) (o : Obstruction (m+1) r G H) (s : Previous m r)
    (ht : T = ext n (m+1)) (l : baseRate z ≤ exteriorAverage (m+1) r G H)
    {i : Fin n} (hi : Last M i) (j : Fin n) :
    ∃ b : ℝ, (0 ≤ b ∧ b ≤ 1) ∧ SelectorConditions (m := m) (r := r) ⟨G,H,M,T,i,j,b⟩ z := by
  have hr := p.hr
  have hm := p.hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ T := by
    rw [ht]
    exact ⟨X,hx,fun a h => mem_filter.mpr ⟨mem_univ _,off a h⟩⟩
  have a : baseRate z ≤ density m t T G H := by rw [ht]; exact l
  obtain ⟨b,v,w,x,y⟩ := p.selector_matrix o.toPair s.both hit hi (base_rate z).1 (base_rate z).2 a
  refine ⟨b,⟨v,?_⟩,v,w,x,y⟩
  have u := mul_nonneg (x_pos hm).le v
  unfold slope at x
  linarith only [x,u,weight_half hm (by omega : 2 ≤ t)]

theorem in_window (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (s : Previous m r) :
    Window (m+1) r (coordinates (m+1) r G H) := by
  rcases hm.eq_or_lt with rfl|u
  · exact three_window hr pop o
  subst n
  exact windows_certified _ _ (by omega) hr s.smaller G H o

theorem realize (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (s : Previous m r) (o : Obstruction (m+1) r G H)
    (v : InRegion (m+1) r (coordinates (m+1) r G H) z) (cap : CheckedCaps m r z) :
    ∃ u : Setup n m r, Admissible u z ∧ u.G = G ∧ u.H = H := by
  subst n
  have p := initial hm hr rfl
  have w := in_window hm hr rfl o s
  obtain ⟨i,hi⟩ := p.last
  obtain ⟨j,hj⟩ := p.first
  obtain ⟨b,hb,c⟩ := selector_chosen p o s rfl (endpoints w v).2 hi j
  exact ⟨⟨G,H,_,_,i,j,b⟩,⟨⟨p,o.toOnLine,hi,hj,hb,p.limits o.toOnLine v cap⟩,
    s,rfl,o,w,v,c⟩,rfl,rfl⟩

theorem Admissible.floor {u : Setup n m r} (h : Admissible u z) :
    Floor (m+1) r z ≤ assignment u z (varIdx z) := by
  rw [(special u z).2]
  exact (endpoints h.window h.region).1

#print axioms selector_chosen
#print axioms in_window
#print axioms realize
#print axioms Admissible.floor
end Erdos1020.Slice.Traces.Moments
