import Erdos1020General.MidCubic

/-! One slice of the ratio refutes the constraints along a whole interval of
the lower singleton probability. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments

variable {q : Quota ℝ} {w : Values} {P0 P1 g0 g1 t0 x0 x1 h : ℝ} {c : Strip ℝ}

/-- The ramp uses one angle beyond the slice, no angle, or the chord of the slice. -/
def Angles (t0 x0 x1 : ℝ) (c : Strip ℝ) :=
  (x0 = t0 ∧ x1 = c.t1) ∨ (x0 = c.al ∧ x1 = c.al ∧ (c.al = 0 ∨ c.t1 ≤ c.al))

structure Tested (q : Quota ℝ) (P0 P1 g0 g1 t0 x0 x1 : ℝ) (c : Strip ℝ) : Prop where
  allowed : Allowed q c
  angles : Angles t0 x0 x1 c
  head0 : c.u ≤ head q P0 g0 c
  head1 : c.u ≤ head q P1 g1 c
  low0 : Bern (lowAt q P0 P1 g0 g1 x0 c)
  low1 : Bern (lowAt q P0 P1 g0 g1 x1 c)
  high0 : Bern (highAt q P0 P1 g0 g1 t0 x0 c)
  high1 : Bern (highAt q P0 P1 g0 g1 c.t1 x1 c)

theorem slope_chord (d : Proper q) (g : ℝ) {a b s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    line (q.slope g a) (q.slope g b) s ≤ q.slope g (line a b s) := by
  have p := mul_nonneg (mul_nonneg d.f.le (mul_nonneg s0 (sub_nonneg.mpr s1))) (sq_nonneg (b-a))
  have e : q.slope g (line a b s)-line (q.slope g a) (q.slope g b) s =
      q.f*(s*(1-s))*(b-a)^2/q.b := by
    unfold Quota.slope line
    ring
  exact sub_nonneg.mp (e ▸ div_nonneg p d.b.le)

theorem ramp_ok (d : Proper q) {P g θ s : ℝ} (p : Possible q P g w) (a : Angles t0 x0 x1 c)
    (hz : w.z = θ*w.T) (s0 : 0 ≤ s) (s1 : s ≤ 1) (eq : θ = line t0 c.t1 s) (pos : 0 < θ)
    (top : θ ≤ c.t1) :
    q.d0+line (q.slope g x0) (q.slope g x1) s*w.T ≤ w.d := by
  rcases a with ⟨a,b⟩|⟨a,b,e⟩
  · rw [a,b]
    have k := slope_chord (q := q) d g (a := t0) (b := c.t1) s0 s1
    rw [← eq] at k
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right k p.T.le)).trans (p.ramp θ pos hz.le)
  have l : line (q.slope g c.al) (q.slope g c.al) s = q.slope g c.al := by unfold line; ring
  rw [a,b,l]
  rcases e with e|e
  · rw [e,Quota.slope,zero_mul,zero_div,zero_mul,add_zero]
    exact p.d
  exact p.ramp c.al (pos.trans_le (top.trans e))
    (hz.le.trans (mul_le_mul_of_nonneg_right (top.trans e) p.T.le))

theorem slice_refutes (d : Proper q) (pc : 0 < q.cap) (t : Tested q P0 P1 g0 g1 t0 x0 x1 c)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (e : Site q (line P0 P1 h) (line g0 g1 h))
    (p : Possible q (line P0 P1 h) (line g0 g1 h) w)
    (l : t0*w.T < w.z) (r : w.z ≤ c.t1*w.T) (n : 0 ≤ t0) : False := by
  have pT := p.T
  let θ := w.z/w.T
  have hz : w.z = θ*w.T := (div_mul_cancel₀ _ pT.ne').symm
  have a : t0 < θ := (lt_div_iff₀ pT).mpr l
  have b : θ ≤ c.t1 := (div_le_iff₀ pT).mpr r
  have u : 0 < c.t1-t0 := sub_pos.mpr (a.trans_le b)
  let s := (θ-t0)/(c.t1-t0)
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr a.le) u.le
  have s1 : s ≤ 1 := (div_le_one u).mpr (sub_le_sub_right b _)
  have eq : θ = line t0 c.t1 s := by
    unfold line s
    rw [mul_div_cancel₀ _ u.ne']
    ring
  have hd : c.u ≤ head q (line P0 P1 h) (line g0 g1 h) c := by
    have k : head q (line P0 P1 h) (line g0 g1 h) c = line (head q P0 g0 c) (head q P1 g1 c) h := by
      unfold head line
      ring
    rw [k]
    exact line_ge h0 h1 t.head0 t.head1
  clear_value s θ
  have x0' := bern_pos low_cubic t.low0 h0 h1
  have x1' := bern_pos low_cubic t.low1 h0 h1
  have y0 := bern_pos high_cubic t.high0 h0 h1
  have y1 := bern_pos high_cubic t.high1 h0 h1
  unfold lowAt at x0' x1'
  unfold highAt at y0 y1
  have x := line_pos s0 s1 x0' x1'
  have y := line_pos s0 s1 y0 y1
  rw [← mix_low] at x
  rw [← mix_high,← eq] at y
  exact refute d e p t.allowed pc hz (ramp_ok d p t.angles hz s0 s1 eq (n.trans_lt a) b) hd x y

#print axioms slope_chord
#print axioms ramp_ok
#print axioms slice_refutes
end Erdos1020.Slice.Traces.Outer.Test.Mid
