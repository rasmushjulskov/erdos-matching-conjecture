import Erdos1020General.PencilPoint

/-! The star variance has a rational expression with three positive denominator factors. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

theorem scalar_star {x y b B : ℝ} (hx : 0 < x) (h : x < 1)
    (hy : 0 < y) (k : y < 1) (hb : 0 < b) :
    let a := 1+x*(1-y)
    let e := b/(1-y+b*y)
    let t := y/((1+x)*(1-y))
    let l := (a-x*y)/(a-x)*((1-y)*e+B*y*e-B*y*e*a)/b
    (a-x)/(a*(a-x*y))*l^2*(1+t) =
      (1+x-2*x*y)*(1-y)*(1-B*x*y)^2/((1+x)*(1-x*y)*(1-y+b*y)^2) := by
  let a := 1+x*(1-y)
  have f : 0 < 1-y := sub_pos.mpr k
  have g : 0 < 1-x*y := sub_pos.mpr ((mul_lt_of_lt_one_right hx k).trans h)
  have e : 0 < a := by unfold a; positivity
  have t : 0 < a-x := by unfold a; linarith only [g]
  have u : 0 < a-x*y := by unfold a; linarith only [g,mul_pos hx f]
  have v : 0 < 1-y+b*y := by positivity
  have w : 1 + y/((1+x)*(1-y)) = a/((1+x)*(1-y)) := by
    unfold a
    field_simp
    ring
  have b1 : (1-y)*(b/(1-y+b*y))+B*y*(b/(1-y+b*y)) - B*y*(b/(1-y+b*y))*a =
      (1-y)*(b/(1-y+b*y))*(1-B*x*y) := by
    unfold a
    ring
  dsimp only
  rw [b1,w]
  change (a-x)/(a*(a-x*y))*((a-x*y)/(a-x)*(_*(b/(1-y+b*y))*(1-B*x*y))/b)^2 *
    (a/((1+x)*(1-y))) = _
  rw [show 1+x-2*x*y = a-x*y by unfold a; ring,show 1-x*y = a-x by unfold a; ring]
  field_simp

theorem star_eq (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    (coordinates (m+1) r G H).vStar = star (exactInputs m r) := by
  have a := p.hm
  have e := p.hr
  have k : 2 ≤ m+1 := by omega
  have l : 2 ≤ r := by omega
  have eq := scalar_star (B := lowWeight m r) (rec_pos (show 1 ≤ m by omega)) (rec_lt a)
    (rec_pos (show 1 ≤ r by omega)) (rec_lt l) (low_pos k l)
  simp only [coordinates,Nat.add_sub_cancel,fail_eq k l,star,exactInputs]
  change _ * (_ * (_ * lowerFail (m+1) r + _ * lowerFail (m+1) r -
    _ * lowerFail (m+1) r * _) / _) ^ 2 * _ = _
  rw [lower_fraction k l]
  exact eq

#print axioms scalar_star
#print axioms star_eq
end Erdos1020.Slice.Traces.Pencil
