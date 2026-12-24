import Erdos1020General.OuterReward

/-! A clipped bound on the positive part. Discard the nonnegative finite correction from the previously proved ramp inequality. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

variable {a : Fin n → ℝ} {C : ℝ} {j : Row n → ℝ}

def rampAt (b : Experiment l n) (C : ℝ) (i : Fin l) (X : Row n) :=
  Clip.ramp C (lin b.a X+b.S i)

theorem low_clip (p : 0 < C) (x s : ℝ) {k : ℝ} (t : 0 ≤ k) :
    x*posPart (x+s) ≤ C*posPart x+Clip.charge k C s x := by
  have v := Clip.ramp_le p (x+s)
  have w := Clip.ramp_nonneg p (x+s)
  have a : x*Clip.ramp C (x+s) ≤ posPart x := by
    rcases le_total 0 x with e|e
    · exact (mul_le_of_le_one_right e v).trans (le_max_left _ _)
    exact (mul_nonpos_of_nonpos_of_nonneg e w).trans (le_max_right _ _)
  have q : C*(x*Clip.ramp C (x+s)) = x*(posPart (x+s)-Clip.excess C (x+s)) := by
    rw [mul_left_comm,Clip.ramp,mul_div_cancel₀ _ p.ne']
    rfl
  unfold Clip.charge
  linarith only [mul_le_mul_of_nonneg_left a p.le,q,mul_nonneg (mul_nonneg t (sq_nonneg x)) w]

theorem clipped (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (p : 0 < C) (le : ∀ i, Clip.ell n r*a i ≤ C) (s : ℝ) :
    ip r (lin a) (goodPart a s) ≤ C*mean r (fun X => posPart (lin a X))+
      inflation n r*variance r a*mean r (fun X => Clip.ramp C (lin a X+s)) := by
  have t := Clip.ell_pos hr hn
  have z : 0 ≤ Clip.correction n r := by unfold Clip.correction Clip.B; positivity
  have e := Clip.slice s hr hn ha (div_pos p t) (fun i => (le_div_iff₀ t).mpr (by
    rw [mul_comm]; exact le i))
  rw [mul_div_cancel₀ _ t.ne',← variance_eq (by omega) hn ha] at e
  apply le_trans _ (add_le_add le_rfl e)
  unfold mean
  rw [← avg_mul_left,← avg_add]
  exact avg_mono fun X _ => low_clip p (lin a X) s z

theorem positive_le (h : Observed m r v b) :
    mean (r-1) (fun X => posPart (lin b.a X)) ≤ b.value r := by
  rw [value,ev_swap]
  refine avg_mono fun X _ => ?_
  apply max_le
  · have u : avg b.D (fun i => lin b.a X+b.S i) = lin b.a X := by
      rw [avg_add,avg_const h.ne,h.center,add_zero]
    exact u.ge.trans (avg_mono fun _ _ => le_max_left _ _)
  exact div_nonneg (sum_nonneg fun i _ => b.plus_nn i X) (by positivity)

theorem marks_clip (h : Observed m r v b) (p : 0 < C)
    (le : ∀ i, Clip.ell n (r-1)*b.a i ≤ C) :
    b.first r ≤ C*b.value r+inflation n (r-1)*b.V r*b.ev r (b.rampAt C) := by
  have hr := h.shape.hr
  have hn := h.shape.room
  have t := avg_mono (A := b.D) fun i _ => clipped (by omega : 2 ≤ r-1) (by omega)
    h.zero p le (b.S i)
  rw [avg_add,avg_const h.ne,avg_mul_left] at t
  exact t.trans (add_le_add (mul_le_mul_of_nonneg_left (positive_le h) p.le) le_rfl)

theorem ramp_point (p : 0 < C) (x : ℝ) {w : ℝ} (lo : 0 ≤ w) (hi : w ≤ 1) :
    C*Clip.ramp C x ≤ C*w + posPart x-w*posPart x := by
  have e := mul_le_mul_of_nonneg_left (Clip.ramp_le p x) p.le
  have z : C*Clip.ramp C x ≤ posPart x := by
    rw [Clip.ramp,mul_div_cancel₀ _ p.ne']
    exact sub_le_self _ (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left e lo,mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hi)]

theorem charge_ramp (h : Observed m r v b) (t : Portion r b j) (p : 0 < C) :
    C*b.ev r (b.rampAt C) ≤ C*mean (r-1) j+b.value r-ip (r-1) (lin b.a) j := by
  have s : b.ev r (fun i X => C*b.rampAt C i X) ≤
      b.ev r (fun i X => C*j X+b.plus i X-j X*b.plus i X) :=
    ev_mono fun i _ X hx => ramp_point p _ (t.range _ hx).1 (t.range _ hx).2
  rw [ev_mul,ev_sub,ev_add,ev_mul,ev_rows _ _ _ h.ne] at s
  exact s.trans (sub_le_sub_left (portion_first h t).1 _)

end Experiment

#print axioms Experiment.low_clip
#print axioms Experiment.clipped
#print axioms Experiment.positive_le
#print axioms Experiment.marks_clip
#print axioms Experiment.charge_ramp
end Erdos1020.Slice.Traces.Outer
