import Erdos1020General.MidBands

/-! Interpret one rank range at an arbitrary integer pair. The right edge zero denotes the infinite tail. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
variable {i j : ℕ} {d : Rank ℝ}

structure Span (κ i m r : ℕ) (d : Rank ℝ) : Prop where
  hk : 48 ≤ κ
  km : κ ≤ m
  hm : 48 ≤ m
  hi : 3 ≤ i
  ir : i ≤ r
  e : Edges κ i d
  p : Positive d
  c : Columns κ i d
  upper : R r ≤ d.U
  lt : d.E ≤ lowerFail (m+1) r

open scoped Arithmetic in
def axis (κ i j : ℕ) (d : Rank Wire) : Check :=
  checkEdges κ i d &&ₒ checkPositive d &&ₒ checkColumns κ i d &&ₒ
  if j = 0 then 1 ≤ₒ d.U &&ₒ d.E ≤ₒ 32/87
  else 1-1/number j ≤ₒ d.U &&ₒ d.E ≤ₒ atRank j

theorem span {b : Rank Wire} (hi : 3 ≤ i) (hk : 48 ≤ κ) (km : κ ≤ m) (t : Cuts i j r)
    (a : (axis κ i j b).code = true) : Span κ i m r b.read := by
  obtain ⟨hl,hu⟩ := t
  have hm := hk.trans km
  have hr := hi.trans hl
  have h := (axis κ i j b).sound a
  unfold axis at h
  split_ifs at h with hj
  · obtain ⟨e,p,c,u,l⟩ := h
    exact ⟨hk,km,hm,hi,hl,Edges.sound _ _ _ e,Positive.sound _ p,Columns.sound _ _ _ c,
      (sub_le_self 1 (by positivity : 0 ≤ 1/(r:ℝ))).trans u,le_trans l (From48.low_infty hm hr)⟩
  obtain ⟨e,p,c,u,l⟩ := h
  have s := hu.resolve_left hj
  have x := one_div_le_one_div_of_le (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ j by exact_mod_cast s)
  exact ⟨hk,km,hm,hi,hl,Edges.sound _ _ _ e,Positive.sound _ p,Columns.sound _ _ _ c,
    (sub_le_sub_left x 1).trans u,le_trans l (From48.low_finite hm hr s)⟩

namespace Span
variable (z : Span κ i m r d)
include z

theorem hr : 3 ≤ r := z.hi.trans z.ir
theorem hm' : 2 ≤ m := le_trans (by decide) z.hm
theorem x : 0 < xParam m := x_pos z.hm'
theorem xmax : xParam m ≤ 1/(κ:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast (show 0 < κ by have := z.hk; omega))
    (by exact_mod_cast z.km)
theorem k0 : 0 < 1/(κ:ℝ) := z.x.trans_le z.xmax
theorem k1 : 1/(κ:ℝ) ≤ 1/48 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast z.hk)
theorem k2 : 1/(κ:ℝ) < 1 := z.k1.trans_lt (by norm_num)
theorem k3 : 0 < 1-1/(κ:ℝ) := sub_pos.mpr z.k2
theorem lower : d.R ≤ R r := by
  have := z.hi
  exact z.e.ra.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast z.ir)) _)

theorem R0 : 0 < R r := z.e.rp.trans_le z.lower
theorem ru : 0 < d.U := z.R0.trans_le z.upper
theorem rt : R r ≤ 1 := z.upper.trans z.e.up
theorem ys : 1-d.U ≤ 1/(r:ℝ) := by have := z.upper; unfold R at this; linarith only [this]
theorem yt : 1/(r:ℝ) ≤ 1-d.R := by have := z.lower; unfold R at this; linarith only [this]
theorem bound : lowerFail m r ≤ d.F := (high_any (by have := z.hk; omega) z.km z.hi z.ir).trans z.e.fe
theorem drop : lowerFail (m+1) r ≤ lowerFail m r := lower_drop z.hm' (by have := z.hr; omega)
theorem low : d.E ≤ lowerFail m r := z.lt.trans z.drop
theorem high : lowerFail (m+1) r ≤ d.F := z.drop.trans z.bound
theorem elo : 0 < lowerFail (m+1) r := z.e.ep.trans_le z.lt
theorem ehi : lowerFail (m+1) r < 1 := z.high.trans_lt z.e.f1
theorem flo : 0 < lowerFail m r := z.elo.trans_le z.drop
theorem fhi : lowerFail m r < 1 := z.bound.trans_lt z.e.f1
theorem f : 0 < d.F := z.e.ep.trans_le z.e.ef
theorem r2 : 2 ≤ (r:ℝ)-1 := by linarith only [show (3:ℝ) ≤ r by exact_mod_cast z.hr]
theorem rp : 0 < (r:ℝ)-1 := lt_of_lt_of_le (by norm_num) z.r2
theorem ip : 0 < (i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < i by have := z.hi; omega))
theorem it : (i:ℝ)-1 ≤ (r:ℝ)-1 := sub_le_sub (by exact_mod_cast z.ir) le_rfl

end Span

#print axioms span
#print axioms Span.lower
#print axioms Span.high
end Erdos1020.Slice.Traces.Outer.Test.Mid
