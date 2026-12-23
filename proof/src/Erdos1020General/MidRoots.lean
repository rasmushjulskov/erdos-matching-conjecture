import Erdos1020General.MidPulse
import Erdos1020General.MidRead

/-! Normalize the two root estimates by the mass. The second one also
subtracts the linear energy forced by a correlation proved before. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Boxed
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} (p : Boxed κ i m r d b w v)
include p

variable {u g N : ℝ} {s : Step ℝ}

theorem residual (h : 0 ≤ u) (res : w.cost-d.om*w.q^2*d.R*u ≤ N^2)
    (f : u*(R r*v.w) ≤ a.V r) : v.E-omegaR m r*v.Q^2*a.V r ≤ N^2*v.w := by
  have t := mul_le_mul p.z.om (pow_le_pow_left₀ p.t.q.le p.floor 2)
    (sq_nonneg _) p.z.o.le
  have z := mul_nonneg p.z.e.om.le (sq_nonneg w.q)
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left p.z.lower z) h) p.W.le
  have g' := mul_le_mul t f (mul_nonneg h p.nw.le)
    (mul_nonneg p.z.o.le (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right res p.W.le,p.energy,k,g']

/-- The variance cannot exceed the value that uses all of the energy. -/
theorem ceiling (k : Observed m r v a) (t : RangeAt b r v (a.V r))
    (h : (0 < b.hi ∧ b.hi ≤ w.roof) ∨ w.cost ≤ d.om*w.q^2*d.R*w.roof) :
    a.V r ≤ w.roof*(R r*v.w) := by
  rcases h with ⟨x,y⟩|h
  · exact (t.2.resolve_left x.ne').trans (mul_le_mul_of_nonneg_right y p.nw.le)
  have hr := p.z.hr
  have room := k.shape.room
  have q : 0 ≤ a.V r := variance_pos (by omega) (by omega) _
  have n0 := k.net
  rw [Experiment.tail,unspent] at n0
  have ms : 0 ≤ v.Q^2*MS a.D a.S := mul_nonneg (sq_nonneg _)
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul p.z.om (pow_le_pow_left₀ p.t.q.le p.floor 2) (sq_nonneg _) p.z.o.le) q
  have pos : 0 < d.om*w.q^2 := mul_pos p.z.e.om (sq_pos_of_pos p.t.q)
  apply le_of_mul_le_mul_left _ pos
  have j := mul_le_mul_of_nonneg_right p.z.lower (mul_nonneg pos.le (mul_nonneg p.t.roof.le p.W.le))
  linarith only [n0,ms,e,p.energy,mul_le_mul_of_nonneg_right h p.W.le,j]

theorem sqrt : 0 < Real.sqrt v.w := Real.sqrt_pos.mpr p.W

theorem upper_sqrt : w.A ≤ Real.sqrt v.w := by
  have e := p.t.AL.trans p.f.1
  nlinarith only [e,Real.sq_sqrt p.W.le,p.sqrt]

theorem rootB (h : (1-b.L)*w.roof-g^2 ≤ s.B^2*w.roof) :
    v.u*(1-v.u)-g^2*v.u^2/(w.roof*v.w) ≤ (s.B*v.u/Real.sqrt v.w)^2 := by
  have y := p.t.roof
  have x := p.W
  have e : 1-b.L ≤ s.B^2+g^2/w.roof := by
    rw [← sub_le_iff_le_add',le_div_iff₀ y]
    linarith only [h]
  have a := mul_le_mul (((sub_le_sub_left (p.f.1.trans p.h.mean.1) 1).trans e)) p.h.mean.1 p.W.le
    (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) y.le))
  have c := mul_le_mul_of_nonneg_left a (div_nonneg p.U.le p.W.le)
  have l : v.u/v.w*((1-v.u)*v.w) = v.u*(1-v.u) := by field_simp
  have k : v.u/v.w*((s.B^2+g^2/w.roof)*v.u) =
      (s.B*v.u/Real.sqrt v.w)^2+g^2*v.u^2/(w.roof*v.w) := by
    rw [div_pow,Real.sq_sqrt p.W.le]
    field_simp
  rw [l,k] at c
  linarith only [c]

theorem main_signal :
    d.om/d.R*(1-1/(κ:ℝ)*w.sb/w.q) ≤ omegaR m r/R r*(1-v.bar/v.Q) := by
  have f := fraction p.barred (mul_nonneg p.z.k0.le p.t.sb) p.t.q p.floor
  exact mul_le_mul p.z.omR (sub_le_sub_left f _)
    (sub_nonneg.mpr ((div_le_one p.t.q).mpr p.t.qs)) (div_nonneg p.z.o.le p.z.R0.le)

theorem one_signal :
    v.unit m r ≤ d.xi*w.M/(4*d.T₀)*v.u := by
  apply p.cap.trans
  rw [← mul_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left p.h.mean.1
    (div_nonneg (mul_nonneg p.z.p.xi.le p.t.M) (mul_nonneg (by norm_num) p.z.p.T₀.le))

theorem correction :
    xParam m*xi m r/(2*Real.sqrt v.w) ≤ 1/(κ:ℝ)*d.xi/(2*w.A) := by
  have h := p.z.xi_bounds.2
  have i : 0 < xi m r := by
    rw [xi_eq p.z.hm' p.z.hr]
    exact add_pos zero_lt_one (div_pos (sub_pos.mpr p.z.fhi) p.z.rp)
  exact fraction (mul_le_mul p.z.xmax h i.le p.z.k0.le) (mul_nonneg p.z.k0.le p.z.p.xi.le)
    (mul_pos (by norm_num) p.t.A) (mul_le_mul_of_nonneg_left p.upper_sqrt (by norm_num))

theorem second_signal (pos : 0 < s.G) (pb : 0 ≤ s.B) :
    1/omegaR m r*(s.G*Real.sqrt v.w+xParam m*(xi m r/2))*(s.B*v.u/Real.sqrt v.w) ≤
      s.B*(s.G+1/(κ:ℝ)*d.xi/(2*w.A))/d.om*v.u := by
  have u := add_le_add (le_refl s.G) p.correction
  have h := p.z.p.xi
  have e := p.t.A
  have k := p.z.k0
  have t := fraction (mul_le_mul_of_nonneg_left u pb)
    (mul_nonneg pb (by positivity)) p.z.e.om p.z.om
  apply le_trans _ (mul_le_mul_of_nonneg_right t p.U.le)
  exact le_of_eq (by have := p.sqrt; have := p.z.o; field_simp)

theorem scaled_cost :
    xParam m/(R r*v.Q) ≤ 1/(κ:ℝ)/(d.R*w.q) :=
  fraction p.z.xmax p.z.k0.le (mul_pos p.z.e.rp p.t.q)
    (mul_le_mul p.z.lower p.floor p.t.q.le p.z.R0.le)

end Boxed

#print axioms Boxed.residual
#print axioms Boxed.ceiling
#print axioms Boxed.rootB
#print axioms Boxed.main_signal
#print axioms Boxed.second_signal
end Erdos1020.Slice.Traces.Outer.Test.Mid
