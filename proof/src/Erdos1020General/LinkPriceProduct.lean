import Erdos1020General.LinkPriceResponse
import Erdos1020General.OuterShadow

/-! A weighted square on the free r-layer. The mean is at least five
eighths of the pointwise upper bound. This yields the coefficient 7/5
after subtraction of the squared covariance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

theorem point_square {f u : ℝ} (hu : 0 < u) (hf : 0 ≤ f) (hi : f ≤ 8/5*u)
    (l v : ℝ) :
    ((f-u)*l)^2 ≤ u^2*l^2 - 4/5*v*(f*l) + (2/5*v^2/u)*f := by
  apply (mul_le_mul_iff_right₀ hu).mp
  rw [mul_add,← mul_assoc u _ f,mul_div_cancel₀ _ hu.ne']
  linarith only [mul_nonneg (mul_nonneg hu.le (mul_nonneg hf (sub_nonneg.mpr hi)))
    (sq_nonneg l),mul_nonneg hf (sq_nonneg (u*l-v))]

theorem weighted_product {α : Type*} {D : Finset α} (ne : D.Nonempty)
    {f l : α → ℝ} {u v : ℝ} (hu : 0 < u) (hf : ∀ i ∈ D, 0 ≤ f i ∧ f i ≤ 8/5*u)
    (h : avg D f = u) (z : avg D l = 0)
    (hl : dot D l l = v) (he : dot D f l = v) :
    let g := fun i => (f i-u)*l i-v
    avg D g = 0 ∧ dot D g g ≤ v*(u^2-7/5*v) := by
  let k := fun i => (f i-u)*l i
  have t : avg D k = v := by
    unfold k
    simp only [sub_mul,avg_sub,avg_mul_left,z,mul_zero,sub_zero]
    exact he
  have e := avg_mono fun i hi => point_square hu (hf i hi).1 (hf i hi).2 (l i) v
  rw [avg_add,avg_sub,avg_mul_left,avg_mul_left,avg_mul_left,h,div_mul_cancel₀ _ hu.ne'] at e
  have el : (avg D fun i => l i ^ 2) = v := by simpa only [dot,← sq] using hl
  change (avg D fun i => k i^2) ≤ u^2*(avg D fun i => l i ^ 2) -
    4/5*v*(dot D f l) + 2/5*v^2 at e
  rw [el,he] at e
  change (avg D fun i => k i-v) = 0 ∧
    (avg D fun i => (k i-v)*(k i-v)) ≤ _
  rw [avg_sub,t,avg_const ne,sub_self]
  refine ⟨rfl,?_⟩
  have w := Outer.shift_square ne k
  rw [t] at w
  simp only [← sq]
  rw [w]
  linarith only [e]

def offLevel (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  avg (layer r (ground a)) (scaled m r G H)

theorem product (p : Frame m r M T) (o : Pair (m+1) r G H) (a : Fin n)
    (high : (lowWeight (m+1) r)⁻¹ ≤ 8/5*offLevel m r a G H) :
    let D := layer r (ground a)
    let f := crossTerm m r a G H
    let v := energyOff m r a G H
    let u := offLevel m r a G H
    avg D f = 0 ∧ dot D f f ≤ v*(u^2-7/5*v) := by
  have hr := p.hr
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have room := Peak.room p a
  have ht : 1 ≤ r := by omega
  have pos := inv_pos.mpr b
  have z := minus_zero p a G H
  refine weighted_product (powersetCard_nonempty.mpr room.le)
    (f := scaled m r G H) (l := linearOff m r a G H) (u := offLevel m r a G H)
    (v := energyOff m r a G H) (by linarith only [pos,high]) ?_ rfl ?_ rfl ?_
  · intro X hx
    have d := o.blend_prob (by omega) m p.hm X
      (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩)
    exact ⟨mul_nonneg pos.le d.1,(mul_le_of_le_one_right pos.le d.2).trans high⟩
  · rw [linearOff,restricted_lin _ room.le,z,mul_zero]
  exact lin_form ht room (scaled m r G H) z

theorem product_factor (p : Frame m r M T) (a : Fin n) :
    Slice.factor (ground a).card r (r-1-1) 1 =
      xParam m^2 * ((1-2*(1/(r:ℝ)))/gap2 m r) := by
  have hr := p.hr
  have hm := p.hm
  have h := sizes a hm hr p.ground
  have q : (ground a).card-(r-1-1) = m*r := by omega
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have b := Nat.mul_le_mul_right r hm
  have d : 0 < (m:ℝ)*r-2 := sub_pos.mpr (by exact_mod_cast (show 2 < m*r by omega))
  rw [Slice.factor,h.2.1,q,ratio_one,ratio_one,Nat.cast_sub (by omega : 2 ≤ m*r),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1 ≤ r-1),Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,xParam,(gaps hm hr).2.1]
  field_simp
  ring

theorem project_bound (p : Frame m r M T) (o : Pair (m+1) r G H) (a : Fin n)
    (high : (lowWeight (m+1) r)⁻¹ ≤ 8/5*offLevel m r a G H)
    {s : ℝ} (enough : (offLevel m r a G H)^4 ≤ 28/5*s^2) :
    let f := projected m r a G H
    avg (parents r a) f = 0 ∧ dot (parents r a) f f ≤
      xParam m^2 * ((1-2*(1/(r:ℝ)))/gap2 m r)*s^2 := by
  have hr := p.hr
  have h := (sizes a p.hm hr p.ground).1
  obtain ⟨z,u⟩ := product p o a high
  refine ⟨(avg_disj_marginal _ _ _ (by omega : r-1-1+r ≤ (ground a).card) _).trans z,?_⟩
  rw [← product_factor p a]
  apply le_trans (cross_bound (show r+(r-1-1) ≤ (ground a).card by omega) 1 _
    (Van.centered z))
  apply mul_le_mul_of_nonneg_left (u.trans _) (Peak.factor_nn ..)
  linarith only [sq_nonneg (5*offLevel m r a G H^2-14*energyOff m r a G H),enough]

#print axioms weighted_product
#print axioms product
#print axioms product_factor
#print axioms project_bound
end Erdos1020.Slice.LinkPrice
