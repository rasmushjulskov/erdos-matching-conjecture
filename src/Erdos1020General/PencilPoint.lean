import Erdos1020General.PencilBoundary
import Erdos1020General.WireSource

/-! Scalar parameters for the complete interval between the star and the clique. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

def left (q : Inputs) := q.b*q.y/(1-q.y+q.b*q.y)
def along (q : Inputs) (z : ℝ) := left q + (1-left q)*z

def atScore (q : Inputs) (z : ℝ) : Point :=
  let e := along q z
  let c := q.x*(1-q.y)/(1-2*q.x*q.y)
  { b := q.b, B := q.B, rho := q.x/(1-q.x*q.y), c := c,
    d := c * (q.x*(1-2*q.y)/(1-3*q.x*q.y)), ell := (1-q.y)*(1-q.x*q.y)
    upper := 1-q.B/(1-q.y+q.B*q.y), g := 1-q.b+q.b*e,
    h := (1-q.b)*(1-e), e := e, u := -q.change*(1-e)/q.b }

def star (q : Inputs) :=
  (1+q.x-2*q.x*q.y)*(1-q.y)*(1-q.B*q.x*q.y)^2 /
    ((1+q.x)*(1-q.x*q.y)*(1-q.y+q.b*q.y)^2)

def cap (q : Inputs) := 11/10*star q

theorem left_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    left (exactInputs m r) = eMin (m+1) r := by
  change _ = 1/(r:ℝ)*lowerFail (m+1) r
  rw [lower_fraction (by omega) (by omega)]
  simp only [left,exactInputs,reciprocal]
  ring

theorem left_lt (hm : 2 ≤ m) (hr : 3 ≤ r) : left (exactInputs m r) < 1 := by
  rw [left_eq hm hr,eMin]
  refine lt_of_le_of_lt ?_ (rec_lt (by omega : 2 ≤ r))
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (target_nonneg _ _))

theorem along_eq (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ along (exactInputs m r) z = excess r G H := by
  have hr := p.hr
  have hm := p.hm
  have u := sub_pos.mpr (left_lt hm hr)
  have f : left (exactInputs m r) ≤ excess r G H := by
    rw [left_eq hm hr]
    exact o.edge (by omega) (by omega) p.ground
  have a : excess r G H ≤ 1 := by
    rw [← gap_mean p.within.le]
    exact (o.gap_prob (by omega)).mean_range.2
  refine ⟨(excess r G H - left (exactInputs m r))/(1-left (exactInputs m r)),
    div_nonneg (sub_nonneg.mpr f) u.le, (div_le_one u).mpr (by linarith only [a]),?_⟩
  rw [along,mul_div_cancel₀ _ u.ne',add_sub_cancel]

theorem outside (p : Frame m r M T) :
    let q := exactInputs m r
    rate n r = q.x/(1-q.x*q.y) ∧
    lo r (n-r) = q.x*(1-q.y)/(1-2*q.x*q.y) ∧
    ((r-2:ℕ):ℝ)/(n-r-2:ℕ) = q.x*(1-2*q.y)/(1-3*q.x*q.y) := by
  have hm := p.hm
  have hr := p.hr
  have h : 6 ≤ m*r := by
    simpa using Nat.mul_le_mul hm hr
  have hh : (6:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast h
  have t := (off_size hm (by omega) p.ground).1
  have e : 0 < (m:ℝ) := by positivity
  have f : 0 < (r:ℝ) := by positivity
  have a : 0 < 1-1/(m:ℝ)*(1/(r:ℝ)) := by field_simp; linarith
  have b : 0 < 1-2*(1/(m:ℝ))*(1/(r:ℝ)) := by field_simp; linarith
  have c : 0 < 1-3*(1/(m:ℝ))*(1/(r:ℝ)) := by field_simp; linarith
  have d : 0 < (m:ℝ)*r-1 := by linarith
  have i : 0 < (m:ℝ)*r-1-1 := by linarith
  have j : 0 < (m:ℝ)*r-1-2 := by linarith
  simp only [exactInputs,reciprocal,rate,lo,t,Nat.cast_sub (show 2 ≤ m*r-1 by omega),
    Nat.cast_sub (show 1 ≤ m*r-1 by omega),Nat.cast_sub (show 1 ≤ m*r by omega),
    Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_sub (show 2 ≤ r by omega),Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_mul]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem atScore_eq (p : Frame m r M T) (o : OnLine (m+1) r G H) {z : ℝ}
    (h : along (exactInputs m r) z = excess r G H) :
    atScore (exactInputs m r) z = actual m r G H := by
  have hr := p.hr
  have f : 1 - lowWeight m r/(1-1/(r:ℝ)+lowWeight m r*(1/(r:ℝ))) = target m r := by
    rw [← lower_fraction p.hm (by omega),lowerFail,sub_sub_cancel]
  have e : -(gap m r)*(1-excess r G H)/lowWeight (m+1) r = avgSlack m r G H := by
    rw [o.slack_mean p.within.le,gap,← p.ground]
    ring
  obtain ⟨a,b,c⟩ := outside p
  simp only [atScore,h,actual,hi,a,b,c,o.densities.1,o.densities.2]
  simp only [exactInputs,reciprocal,xParam,f,e,upWeight]

#print axioms left_eq
#print axioms along_eq
#print axioms outside
#print axioms atScore_eq
end Erdos1020.Slice.Traces.Pencil
