import Erdos1020General.OuterNormalize

/-! Recombine the raw moments and the clipped bound. All divisions involve positive quantities before cancellation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

namespace Calibrated
variable {q : Quota ℝ} {j : Row n → ℝ} {P g : ℝ} {i : Fin n}

theorem ramps {D V F δ t U α : ℝ} (pos : Proper q) (pd : 0 < D) (pv : 0 < V)
    (pu : 0 < U) (cap : U ≤ q.b) (d : q.d0*U ≤ D) (lo : V-F ≤ g*V)
    (pa : 0 < α) (u : t ≤ q.f) (d0 : 0 ≤ δ)
    (a : F ≤ (q.f*α*(V/D))*D+t*V*δ)
    (k : q.f*α*(V/D)*δ ≤ q.f*α*(V/D)*q.mass+D-q.d0*U) :
    q.d0+q.slope g α*(V/D) ≤ D/U := by
  rw [mul_assoc,div_mul_cancel₀ _ pd.ne'] at a
  have v : 1-g ≤ q.f*α+q.f*δ := by
    apply le_of_mul_le_mul_right _ pv
    linarith only [lo,a,mul_le_mul_of_nonneg_right u (mul_nonneg pv.le d0)]
  have y : α*((1-g)-q.f*(q.mass+α))*(V/D) ≤ D-q.d0*U := by
    linarith only [k,mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ α*(V/D))]
  rw [Quota.slope,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ pos.b]
  have z : 0 ≤ D/U-q.d0 := sub_nonneg.mpr ((le_div_iff₀ pu).mpr d)
  exact y.trans (le_trans (by rw [sub_mul,div_mul_cancel₀ _ pu.ne'])
    (mul_le_mul_of_nonneg_left cap z))

variable (c : Calibrated m r v b q j P g)
include c

theorem slopes (cap : ∀ j, b.a j ≤ b.a i) (α : ℝ) (pa : 0 < α)
    (up : b.a i ≤ α*(b.V r/b.value r)) :
    q.d0+q.slope g α*(b.V r/b.value r) ≤ b.value r/unit r v := by
  let C := q.f*α*(b.V r/b.value r)
  have pd := c.pos
  have pv := c.var
  have pf := c.proper.f
  have p : 0 < C := by unfold C; positivity
  have hr := c.h.shape.hr
  have hn := c.h.shape.room
  have e := Clip.ell_pos (by omega : 2 ≤ r-1) (by omega : r-1 < n)
  have u (i') : Clip.ell n (r-1)*b.a i' ≤ C := by
    unfold C
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((cap i').trans up) e.le).trans
      (mul_le_mul_of_nonneg_right c.size (by positivity))
  have g0 : 0 ≤ b.ev r (b.rampAt C) := ev_nn fun _ _ _ _ => Clip.ramp_nonneg p _
  have j := charge_ramp c.h c.t p
  have b1 := mul_le_mul_of_nonneg_left c.thin p.le
  exact ramps c.proper pd pv c.scale.1 c.scale.2 c.floor c.first pa
    c.rank g0 (marks_clip c.h p u)
    (by change C*_ ≤ C*_+_-_;linarith only [j,b1,c.d])

theorem extract : ∃ w, Possible q P g w := by
  obtain ⟨i,hi,cap⟩ := c.top
  have hd := c.pos
  have hv := c.var
  have u := c.scale.1
  have g0 := c.probs.2.1
  obtain ⟨j0,j1⟩ := paid_bounds c.h hi.le
  refine ⟨b.normalized r v (b.a i),c.probs.2.2.1,g0,(le_div_iff₀ u).mpr c.floor,div_pos hv hd,
    ?_,?_,hi,c.label i,div_nonneg j0 hd.le,?_,?_,?_,c.reduce hi cap,?_,c.slopes cap⟩
  · dsimp only [normalized]
    rw [div_mul_div_comm,mul_comm (unit r v),mul_div_mul_left _ _ hd.ne']
    exact (le_div_iff₀ u).mpr c.low
  · rcases c.high with z|⟨t,p⟩
    · exact Or.inl z
    exact Or.inr ((div_le_iff₀ hd).mpr (t.trans (mul_le_mul_of_nonneg_left c.floor p.le)))
  · exact (div_le_iff₀ hd).mpr (j1.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub c.ceiling le_rfl) hd.le))
  · exact (le_div_iff₀ hv).mpr (by linarith only [c.first])
  · exact prices hd u c.second c.first c.probs.1 c.budget (add_nonneg (mul_nonneg g0 hv.le) j0)
  dsimp only [normalized]
  field_simp
  linarith only [c.mixed]

end Calibrated

end Experiment

#print axioms Experiment.Calibrated.ramps
#print axioms Experiment.Calibrated.slopes
#print axioms Experiment.Calibrated.extract
end Erdos1020.Slice.Traces.Outer
