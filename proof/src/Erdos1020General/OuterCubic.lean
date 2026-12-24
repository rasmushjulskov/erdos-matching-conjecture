import Erdos1020General.OuterCubicStep
import Erdos1020General.OuterExperiment

/-! Keep the negative quadratic term in the cubic by using one common tangent through both averages. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {a : Fin n → ℝ} {Y : Row n} {z : ℝ}

theorem scale_ell (hr : 2 ≤ r) (hn : r < n) :
    cutScale n r*Clip.ell n r = r := by
  rw [scale_eq hr hn,div_mul_cancel₀ _ (Clip.ell_pos hr hn).ne']

theorem cubic_parent (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < z) (cap : ∀ i, a i ≤ z) (s p : ℝ) :
    let C := fun X => increment (lin a) X Y
    let y := goodPart a s
    cutScale n r*extend Y (fun X => C X*y X^2) ≤ 2*(inflation n r*variance r a)*extend Y y+
      (Clip.ell n r*z-2*p)*(cutScale n r*extend Y (fun X => C X*y X))+(r:ℝ)*z*p^2 := by
  intro C y
  let c := fun i => C (insert i Y)
  let d := fun i => y (insert i Y)
  have he := Clip.space_free hn hy
  have hp := Clip.ell_pos hr hn
  have cz : avg Yᶜ c = 0 := (Clip.singleton_mean Y C).symm.trans (jump_zero hn hy _)
  have ck (i) (hi : i ∈ Yᶜ) : c i ≤ Clip.ell n r*z :=
    (jump_shift hr hn ha hy hi).trans_le (Clip.shift_le hr hn cap hy i)
  have y0 (i) (_ : i ∈ Yᶜ) : d i = posPart (extend Y (lin a)+s+c i) := by
    unfold d y goodPart c C increment
    congr 1
    ring
  have step := cubic_one he cz (mul_pos hp pos).le ck y0 p
  have u : cutScale n r*avg Yᶜ (fun i => c i^2) ≤ inflation n r*variance r a := by
    have e := jump_sq hr hn ha hy
    rw [Clip.singleton_mean] at e
    exact e
  have v : 0 ≤ avg Yᶜ d := div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (by positivity)
  have w := mul_le_mul_of_nonneg_right u v
  have b := mul_le_mul_of_nonneg_left step (scale_pos (by omega) hn.le).le
  have t := congrArg (· * (z*p^2)) (scale_ell hr hn)
  simp only [Clip.singleton_mean]
  change cutScale n r*(avg Yᶜ fun i => c i*d i^2) ≤ 2*(inflation n r*variance r a)*avg Yᶜ d+
    (Clip.ell n r*z-2*p)*(cutScale n r*avg Yᶜ (fun i => c i*d i))+(r:ℝ)*z*p^2
  linarith only [w,b,t]

theorem cubic_slice (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (pos : 0 < z) (cap : ∀ i, a i ≤ z) (s p : ℝ) :
    let y := goodPart a s
    ip r (lin a) (fun X => y X^2) ≤ 2*(inflation n r*variance r a)*mean r y+
      (Clip.ell n r*z-2*p)*ip r (lin a) y+(r:ℝ)*z*p^2 := by
  intro y
  have t := avg_mono (A := space (r-1) (Fin n))
    fun _ hy => cubic_parent hr hn ha hy pos cap s p
  have e : (space (r-1) (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  dsimp only at t
  rw [avg_mul_left,avg_add,avg_add,avg_const e,avg_mul_left,avg_mul_left,avg_mul_left] at t
  rw [← return_label hr hn ha,← return_label hr hn ha,← JointAvg.upper r y,
    couples (by omega) hn.le,couples (by omega) hn.le,couples (by omega) hn.le]
  exact t

theorem cubic_marks {l m : ℕ} {w : Report} {b : Experiment l n}
    (h : Observed m r w b) (pos : 0 < z) (cap : ∀ j, b.a j ≤ z) (p : ℝ) :
    let y := fun i => goodPart b.a (b.S i)
    (avg b.D fun i => ip (r-1) (lin b.a) (fun X => y i X^2)) ≤
      2*(inflation n (r-1)*b.V r)*(avg b.D fun i => mean (r-1) (y i))+
      (Clip.ell n (r-1)*z-2*p)*(avg b.D fun i => ip (r-1) (lin b.a) (y i))+
      ((r-1:ℕ):ℝ)*z*p^2 := by
  have hr := h.shape.hr
  have hn := h.shape.room
  have t := avg_mono (A := b.D) fun i _ =>
    cubic_slice (by omega : 2 ≤ r-1) (by omega) h.zero pos cap (b.S i) p
  rw [avg_add,avg_const h.ne,avg_add,avg_mul_left,avg_mul_left] at t
  exact t

#print axioms scale_ell
#print axioms cubic_parent
#print axioms cubic_slice
#print axioms cubic_marks
end Erdos1020.Slice.Traces.Outer
