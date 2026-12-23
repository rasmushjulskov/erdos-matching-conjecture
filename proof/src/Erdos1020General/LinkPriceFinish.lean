import Erdos1020General.LinkPriceRisk
import Erdos1020General.LinkPriceJoint
import Erdos1020General.PeakOrdered

/-! Reduction to three inequalities on one price polygon. The proof
uses only the same-rank predecessor for the insertion step. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Pencil.Calc
attribute [local instance] reals
variable {M T : Row n} {z : Axis ℝ} {b : Fees ℝ} {c : LineData ℝ} {P : ℝ}
open Traces.Peak
variable {u : Tariff ℝ} {d : Burden ℝ} {o : Offer m r}

structure Favorable (z : Axis ℝ) (c : LineData ℝ) (d : Burden ℝ)
    (P a q A k : ℝ) : Prop where
  kv : z.L*k ≤ d.kv
  shift : k*(1/A-q) ≤ (14/25)^2
  profit : z.X*fee z d P a k < c.G+P*(z.l/A-q-c.mu+z.X*c.t*P)

def Profitable (z : Axis ℝ) (c : LineData ℝ) (u : Tariff ℝ) (d : Burden ℝ) (P : ℝ) :=
  Favorable z c d P (u.knot z P) (u.q P) (u.numerator z P/(u.steps z P).d)
    ((u.steps z P).s/u.numerator z P)

namespace Priced
variable (p : Priced m r M T G H a z b c P u d)
include p

theorem account (j : Matches z u P o) (v : Favorable z c d P o.a₀ o.q o.A o.k) :
    Account z b c u d (actual n m r) (excess r G H) P (lam m r) (gain m r) o.k o.a₀ :=
  ⟨p.box,p.t,p.w,p.test,p.endpt,p.p0,p.p1,p.place.lam_floor,p.place.lam_upper,
   p.kpos,p.place.gain_upper,o.price.rate,v.kv,j.a.symm ▸ (p.t.knot0 p.p0 p.p1).le,
   o.price.reserve,p.place.lip p.t⟩

set_option maxHeartbeats 1500000 in
theorem limit (j : Matches z u P o) (v : Favorable z c d P o.a₀ o.q o.A o.k) :
    let f := actual n m r
    let e := excess r G H
    mass f e*P*(lam m r/o.A-o.q) ≤ LF m r a G H +
      ((1-f.xi)*f.b*missing m r G H u.V+mass f e*(c.d+P*c.m)*(e-z.el)+
        mass f e*z.X*fee z d P o.a₀ o.k) := by
  intro f e
  have y := p.account j v
  have hd : 0 ≤ missing m r G H u.V := le_max_left ..
  rw [← p.last]
  rcases le_total (lastMean r a H*(lam m r/o.A-o.q)) (LF m r a G H) with high|under
  · exact high.trans (le_add_of_nonneg_right (y.trivial hd))
  have w := j.mass.trans_le (p.t.ml.trans (mul_le_mul_of_nonneg_right p.place.Rlo p.t.vp.le))
  have hz := j.zed.trans_le ((p.t.floor p.box p.p0 p.p1).trans p.floor)
  have pay := o.payment p.frame p.line.toPair p.ls
    (scaled_left p.frame p.line.toPair) a (by norm_num : (0:ℝ) ≤ 14/25) v.shift
    under p.place.lam2_upper p.t.vp.le w p.off_lower p.off_power p.w.s p.split_root hz
    p.w.j p.short_root
  dsimp only at pay
  apply pay.trans
  rw [p.last]
  exact add_le_add_right (y.bound (p.displacement j) p.reserve_bound p.cost0 hd
    p.higher_bound p.total_bound) _

set_option maxHeartbeats 1000000 in
theorem reject (j : Matches z u P o) (v : Favorable z c d P o.a₀ o.q o.A o.k) : False := by
  have h := p.limit j v
  have u := p.enhanced
  dsimp only [sample,LineData.base,LineData.ask] at u
  have i := mul_lt_mul_of_pos_left v.profit p.box.mass0
  have q := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right p.place.lam_floor o.price.pos.le)
    (mul_nonneg p.box.mass0.le p.p0)
  linarith only [h,u,i,q]

theorem impossible (h : Profitable z c u d P) : False := by
  obtain ⟨o,j⟩ := p.t.build p.place p.p0 p.p1
  apply p.reject j
  rw [j.a,j.q,j.value,j.slope]
  exact h

end Priced

#print axioms Priced.limit
#print axioms Priced.reject
#print axioms Priced.impossible
end Erdos1020.Slice.LinkPrice
