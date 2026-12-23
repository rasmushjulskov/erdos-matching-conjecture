import Erdos1020General.LinkPriceRankCover

/-! The cutoff record used by all three scalar comparisons. Its last
field measures the distance to the limiting reciprocal weight. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ}

structure Place (m r : ℕ) (z : Axis ℝ) : Prop extends Edges z where
  hm : 49 ≤ m
  hr : 3 ≤ r
  x : xParam m ≤ z.X
  ylo : z.Y ≤ 1/(r:ℝ)
  yhi : 1/(r:ℝ) ≤ z.y
  emin : z.E ≤ lowerFail (m+1) r
  emax : lowerFail (m+1) r ≤ z.Ep
  blo : z.b₀ ≤ lowWeight (m+1) r
  bhi : lowWeight (m+1) r ≤ z.b
  Bhi : lowWeight m r ≤ z.B
  near : z.I - xParam m*z.slope ≤ 1/lowWeight (m+1) r - 1

open scoped Arithmetic in
def unity : Wire := 1

open scoped Arithmetic in
def checkPlace (k i j : ℕ) (u : Axis Wire) : Check :=
  (checkEdges u) &&ₒ (u.X =ₒ 1/Outer.Test.number k) &&ₒ
  (u.y =ₒ 1/Outer.Test.number i) &&ₒ
  (u.Y =ₒ if j = 0 then 0 else 1/Outer.Test.number j) &&ₒ
  (u.E ≤ₒ level j) &&ₒ (finiteAt (k+1) i ≤ₒ u.Ep) &&ₒ
  (edge 1 i ≤ₒ 1/u.b₀) &&ₒ (u.I+1 ≤ₒ edge 1 j) &&ₒ
  checkWeights k i j u

theorem place {u : Axis Wire} (hk : 49 ≤ k) (hm : k ≤ m) (hi : 3 ≤ i)
    (b : Cuts i j r) (s : (checkPlace k i j u).code = true) : Place m r u.read := by
  obtain ⟨g,x,y,Y,e,E,l,t,w⟩ := (checkPlace k i j u).sound s
  have v := Edges.sound _ g
  have z : xParam m ≤ u.read.X :=
    (one_div_le_one_div_of_le (by positivity : 0 < (k:ℝ)) (by exact_mod_cast hm : (k:ℝ) ≤ m)).trans_eq x.symm
  have a := upper_weights hk hm hi b v z w
  obtain ⟨hl,hu⟩ := b
  have hr := hi.trans hl
  have l' : reciprocal 1 i ≤ 1/u.read.b₀ := (edge_value (unity) hi).symm.le.trans l
  have t' : u.read.I+1 ≤ reciprocal 1 r :=
    le_trans t (edge_le (v := unity) hr hu (by change (8:ℝ)/9 ≤ 1; norm_num))
  have p := shrink_bounds (by omega : 1 ≤ m) hr
  have la := (reciprocal_anti hi hl (by norm_num : (8:ℝ)/9 ≤ 1)).trans l'
  have ub := lead_bounded (z := u.read) hi hl y l'
  refine ⟨v,hk.trans hm,hr,z,?_,?_,le_trans e (level_le (by omega : 2 ≤ m) hr hu),
    (le_finite (by omega : 2 ≤ k+1) (Nat.succ_le_succ hm) hi hl).trans E,
    (one_div_le_one_div (low_pos (by omega) (by omega)) v.bp).mp (p.2.trans la),a.1,a.2,?_⟩
  · rcases hu with rfl|h
    · exact le_trans Y.le (show (0:ℝ) ≤ 1/(r:ℝ) by positivity)
    rw [ite_eq_right (by omega : j ≠ 0)] at Y
    exact le_trans Y.le (one_div_le_one_div_of_le (by positivity : 0 < (r:ℝ)) (by exact_mod_cast h : (r:ℝ) ≤ j))
  · exact (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ))
      (by exact_mod_cast hl : (i:ℝ) ≤ r)).trans_eq y.symm
  · have f := p.1
    unfold reciprocal at t' f
    unfold xParam
    linarith only [f,t',mul_le_mul_of_nonneg_left ub (show (0:ℝ) ≤ 1/(m:ℝ) by positivity)]

theorem Place.interval (p : Place m r z) {e : ℝ} (l : eMin (m+1) r+1/10 ≤ e)
    (h : e ≤ eMin (m+1) r+3/10) : z.el ≤ e ∧ e ≤ z.ef := by
  have u : z.Y*z.E ≤ eMin (m+1) r := mul_le_mul p.ylo p.emin p.ep.le (by positivity)
  have w : eMin (m+1) r ≤ z.y*z.Ep :=
    mul_le_mul p.yhi p.emax (p.ep.le.trans p.emin) (p.Y0.trans p.ys)
  change _ ∧ e ≤ 3/10+z.y*z.Ep
  exact ⟨by linarith only [p.lo,u,l],by linarith only [w,h]⟩

#print axioms place
#print axioms Place.interval
end Erdos1020.Slice.LinkPrice
