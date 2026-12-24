import Erdos1020General.OuterScalar
import Erdos1020General.MidEntry

/-! Combine the scalar constraints at one value of the ratio of the largest label to `T`.
Every multiplier is free. The result is quadratic in `T`. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open EndTest

variable {q : Quota ℝ} {w : Values} {P g θ v : ℝ} {c : Strip ℝ}

/-- What the constraints need at one pair of probabilities. -/
structure Site (q : Quota ℝ) (P g : ℝ) : Prop where
  pos : 0 < P
  sign : 0 < 1-g
  side : 0 < 2*(1-g)-q.f*g
  curve : EndTest.K q P ≤ q.d0 ∨ EndTest.K q P^2*q.f < 4*q.nu*P*(2*(1-g)-q.f*g)

structure Allowed (q : Quota ℝ) (c : Strip ℝ) : Prop where
  mu : 0 ≤ c.mu
  mu1 : c.mu ≤ 1
  tau : 0 ≤ c.tau
  u : 0 ≤ c.u
  sg : 0 ≤ c.sg

theorem swap_label (e : Site q P g) (h : Possible q P g w) :
    P*w.z ≤ EndTest.K q P-w.d+P*g*w.T := by
  unfold EndTest.K
  linarith only [h.upper,mul_le_mul_of_nonneg_left h.price e.pos.le]

theorem half_label (d : Proper q) (e : Site q P g) (h : Possible q P g w) :
    q.f*w.z ≤ 2*(1-g)*w.T := by
  have hh := e.sign
  have hp := e.pos
  have pt := h.T
  have pf := d.f
  have u := EndTest.d_pos d h
  let L := 2*(1-g)-q.f*g
  have pl : 0 < L := e.side
  by_contra! a
  have b : P*L*w.T < q.f*(EndTest.K q P-w.d) := by
    unfold L
    linarith only [mul_lt_mul_of_pos_left a hp,
      mul_le_mul_of_nonneg_left (swap_label e h) pf.le]
  rcases e.curve with k|k
  · have t : 0 < P*L*w.T := by positivity
    linarith only [b,t,mul_le_mul_of_nonneg_left (k.trans h.d) pf.le]
  have z := (mul_le_mul_of_nonneg_left h.height (mul_pos hp pl).le).trans_lt
    (by rw [← mul_assoc,mul_right_comm (P*L)]; exact mul_lt_mul_of_pos_right b u)
  change EndTest.K q P ^ 2*q.f < 4*q.nu*P*L at k
  linarith only [z,k,mul_nonneg pf.le (sq_nonneg (2*w.d-EndTest.K q P))]

theorem first_cubic (d : Proper q) (e : Site q P g) (h : Possible q P g w) :
    (1-g)^2*w.T*(1+q.extra)+w.B ≤ 2*q.f*q.b*w.d+q.f*w.z*(1-g) := by
  have a := e.sign
  have v := sub_nonneg.mpr h.mass
  have t := half_label d e h
  have x := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.mass) (sub_nonneg.mpr h.mass)) h.T.le
  have y := mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ a.le h.mass 2))
    h.T.le) d.finite
  linarith only [h.cubic,x,y,mul_le_mul_of_nonneg_left t v]

def head (q : Quota ℝ) (P g : ℝ) (c : Strip ℝ) := q.f*((1-g)*(1-c.mu)-2*q.b*P)+c.tau

def rowM (q : Quota ℝ) (P g θ v : ℝ) (c : Strip ℝ) :=
  P*(1-g)*((1-g)*(1+q.extra)-q.f*((1-c.mu)*g+c.mu*θ))-c.tau*P*(g-θ)+(head q P g c-c.u)*v+
    c.sg*P*θ

def rowH (q : Quota ℝ) (P g v : ℝ) (c : Strip ℝ) :=
  (head q P g c-c.u)*q.d0+q.beta*v-(q.f*((1-g)*(1-c.mu))+c.tau)*(q.eps+q.lam*P)-
    P*(q.beta*g+q.err)-c.sg*P*q.Z

def rowN (q : Quota ℝ) (c : Strip ℝ) := q.beta*(q.d0-q.eps)+c.u*q.nu

theorem combine (d : Proper q) (e : Site q P g) (h : Possible q P g w) (m : Allowed q c)
    (hz : w.z = θ*w.T) (hv : q.d0+v*w.T ≤ w.d) (hs : c.u ≤ head q P g c) :
    rowM q P g θ v c*w.T^2+rowH q P g v c*w.T+rowN q c ≤ 0 := by
  have pT := h.T
  have pP := e.pos
  have a := mul_le_mul_of_nonneg_left (first_cubic d e h) (mul_pos pP pT).le
  have j : w.d-q.eps-P*g*w.T ≤ P*w.j := by linarith only [h.upper]
  have b : q.beta*(w.d-q.eps)-P*(q.beta*g+q.err)*w.T ≤ P*w.B*w.T := by
    have t := h.mixed
    rw [sub_le_iff_le_add,div_le_iff₀ pT] at t
    linarith only [mul_le_mul_of_nonneg_left t pP.le,mul_le_mul_of_nonneg_left j d.beta]
  have s := swap_label e h
  unfold EndTest.K at s
  have s1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s
    (add_nonneg (mul_nonneg d.f.le (mul_nonneg e.sign.le (sub_nonneg.mpr m.mu1))) m.tau)) pT.le
  have s2 := mul_le_mul_of_nonneg_left h.site (mul_nonneg (mul_nonneg m.sg pP.le) pT.le)
  have r1 := mul_le_mul_of_nonneg_left hv (mul_nonneg (sub_nonneg.mpr hs) pT.le)
  have r2 := mul_le_mul_of_nonneg_left h.height m.u
  have r3 := mul_le_mul_of_nonneg_left hv d.beta
  rw [hz] at a s1 s2
  unfold rowM rowH rowN
  unfold head at r1 ⊢
  linarith only [a,b,s1,s2,r1,r2,r3]

def low (q : Quota ℝ) (P g v : ℝ) (c : Strip ℝ) := rowH q P g v c+2*c.t*rowN q c
def high (q : Quota ℝ) (P g θ v : ℝ) (c : Strip ℝ) :=
  low q P g v c+(rowM q P g θ v c-c.t^2*rowN q c)*q.cap

theorem refute (d : Proper q) (e : Site q P g) (h : Possible q P g w) (m : Allowed q c)
    (pc : 0 < q.cap) (hz : w.z = θ*w.T) (hv : q.d0+v*w.T ≤ w.d) (hs : c.u ≤ head q P g c)
    (x : 0 < low q P g v c) (y : 0 < high q P g θ v c) : False := by
  have n : 0 ≤ rowN q c :=
    add_nonneg (mul_nonneg d.beta (sub_nonneg.mpr d.ge.le)) (mul_nonneg m.u d.nu.le)
  have t := combine d e h m hz hv hs
  have cap := h.cap.resolve_left pc.ne'
  have s := mul_nonneg n (sq_nonneg (1-c.t*w.T))
  have a : ((rowM q P g θ v c-c.t^2*rowN q c)*w.T+low q P g v c)*w.T ≤ 0 := by
    unfold low
    linarith only [t,s]
  have b : 0 < ((rowM q P g θ v c-c.t^2*rowN q c)*w.T+low q P g v c)*q.cap := by
    have i := mul_nonneg (sub_nonneg.mpr cap) x.le
    have j := mul_pos h.T y
    unfold high at j
    linarith only [i,j]
  exact (mul_pos (pos_of_mul_pos_left b pc.le) h.T).not_ge a

#print axioms half_label
#print axioms first_cubic
#print axioms combine
#print axioms refute
end Erdos1020.Slice.Traces.Outer.Test.Mid
