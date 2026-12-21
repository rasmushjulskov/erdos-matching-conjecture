import Erdos1020General.SizeCost

/-! Endpoint tests that permit a sharper power table on a parameter box. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains Draw

def eLo (k r : ℕ) : Region → ℝ
  | .middle => eMin k r+1/10
  | .far => eMin k r+3/10
  | _ => eMin k r

def eHi (k r : ℕ) : Region → ℝ
  | .middle => eMin k r+3/10
  | .far => 61/100
  | _ => eMin k r+1/10

def vHi (k r : ℕ) (z : Region) : ℝ :=
  let v := (coordinates k r (∅ : Family (k*r-1)) (fun _ => 0)).vStar
  match z with
  | .low => 17/20*v
  | .small | .medium | .large => 11/10*v
  | _ => 9/4

def vCap (m r : ℕ) (a : ℝ) :=
  let b := lowWeight (m+1) r
  let B := lowWeight m r
  ((1-b)*b+(B-b)^2)*(1-a)/(b*b)

structure Sharpen (n m r : ℕ) (z : Region) (C V : ℝ) : Prop where
  pos : posCap n m r (eLo (m+1) r z) (eHi (m+1) r z) ≤ C
  neg : negCap n m r (eHi (m+1) r z) ≤ C
  variance : vHi (m+1) r z ≤ V ∨ vCap m r (eLo (m+1) r z) ≤ V

theorem box_endpoints {z : Region} (u : InRegion (m+1) r (coordinates (m+1) r G H) z) :
    eLo (m+1) r z ≤ excess r G H ∧ excess r G H ≤ eHi (m+1) r z ∧
    energy m r G H ≤ vHi (m+1) r z := by
  cases z <;> simp only [InRegion,Near] at u
  · exact ⟨u.1,u.2.1,u.2.2.2⟩
  · exact ⟨u.1,u.2.1,u.2.2.2⟩
  · exact ⟨u.1,u.2.1,u.2.2.2⟩
  · exact ⟨u.1,u.2.1,u.2.2.2⟩
  all_goals exact ⟨u.1.1,u.1.2.1,u.1.2.2.2⟩

theorem Frame.energy_max (p : Frame m r M T) (o : OnLine (m+1) r G H)
    {a : ℝ} (le : a ≤ excess r G H) : energy m r G H ≤ vCap m r a := by
  have hm := p.hm
  have hr := p.hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f : liftFactor n r ≤ 1 := by
    have e : 1/(r:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by simpa using (show (1:ℝ) ≤ r by exact_mod_cast (show 1 ≤ r by omega)))
    rw [lift_eq hm (by omega) p.ground]
    have x := (x_pos hm).le
    exact (mul_le_of_le_one_right (sub_nonneg.mpr e)
      (sub_le_self _ (by positivity))).trans (sub_le_self _ (by positivity))
  have t : Probability (r-1) H := fun Y _ => o.range Y
  have h := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (lowWeight m r))
    (sub_nonneg.mpr f)) t.mean_range.1) (sub_nonneg.mpr t.mean_range.2)
  have e := p.excess_range o.toPair
  have w := sq_nonneg (lowWeight m r-lowWeight (m+1) r)
  have v := add_nonneg (mul_nonneg (up_nonneg (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)) b.le) w
  have u := mul_nonneg (mul_nonneg w (sub_nonneg.mpr e.2)) (sub_nonneg.mpr e.2)
  have j := o.energy_bound hm (by omega) p.within
  have l := mul_nonneg v (sub_nonneg.mpr le)
  dsimp only [vCap]
  rw [le_div_iff₀ (mul_pos b b)]
  simp only [varLimit,upWeight] at j l
  linarith only [h,u,l,j]

theorem Frame.sharper (p : Frame m r M T) (o : OnLine (m+1) r G H) {z : Region} {C V : ℝ}
    (u : InRegion (m+1) r (coordinates (m+1) r G H) z) (s : Sharpen n m r z C V) :
    (∀ i, |label m r G H i| ≤ C) ∧ energy m r G H ≤ V := by
  obtain ⟨a,b,c⟩ := box_endpoints u
  constructor
  · intro i
    have t := p.region_caps o a b i
    exact abs_le.mpr ⟨(neg_le_neg s.neg).trans t.1,t.2.1.trans (t.2.2.trans s.pos)⟩
  exact s.variance.elim c.trans (p.energy_max o a).trans

#print axioms box_endpoints
#print axioms Frame.energy_max
#print axioms Frame.sharper
end Erdos1020.Slice.Traces
