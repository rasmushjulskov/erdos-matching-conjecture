import Erdos1020General.RankDegrees

/-! At the last marked point the extremum is at one of two possible endpoints, even if its coefficient is negative. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

theorem left_end {N t M₀ a p q z h x b v : ℝ} (n0 : 0 < N) (t0 : 0 < t)
    (weights : M₀*(1+a)=N*a) (r : t*a=1/(1+x))
    (l : -a*q ≤ z) (u : z ≤ q)
    (bnd : N/t*v-z*(N*(h-p)) ≤ M₀*(q-z)*(1-p)) (m1 : b = max (t*q*(h-p)) (q*(1-h)/(1+x))) :
    v ≤ b := by
  rw [m1]
  apply (mul_le_mul_iff_right₀ (div_pos n0 t0)).mp
  rcases le_total (M₀*(1-p)) (N*(h-p)) with c|c
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_pos n0 t0).le)
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ t0.ne']
    linarith only [bnd,mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr u)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos n0 t0).le)
  rw [div_eq_mul_one_div (q*(1-h)),← r]
  have e : N/t*(q*(1-h)*(t*a)) = N*a*q*(1-h) := by field_simp
  rw [e]
  linarith only [bnd,mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr l),
    congrArg (· * (q*(1-p))) weights]

variable (f : Frame m r M T)
include f

theorem endpoints :
    (m:ℝ)*(1+Traces.ratio m r)=n*Traces.ratio m r ∧
    ((r-1:ℕ):ℝ)*Traces.ratio m r=1/(1+xParam m) := by
  have hr := f.hr
  have hm := f.hm
  have e : (n:ℝ) = (m:ℝ)+T.card := by
    have q := congrArg card f.all
    rw [card_union_of_disjoint f.order.disjoint,f.size,card_univ,Fintype.card_fin] at q
    exact_mod_cast q.symm
  have z := card_pos.mpr f.nonempty.2
  rw [f.ratio_eq,e]
  constructor
  · field_simp; ring
  rw [f.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_one,xParam]
  have t : 0 < r-1 := by omega
  rw [show 1+1/(m:ℝ) = ((m:ℝ)+1)/m by field_simp]
  field_simp

theorem first_degree (ha : Final i) (p : Pair (m+1) r G H) {s : ℝ}
    (cap : ∀ j, label m r G H j ≤ s) :
    ip (r-1) H (linear m r G H) ≤
      ((r-1:ℕ):ℝ)*s*(mean (r-1) H-lastMean r i H) := by
  have hr := f.hr
  have hn := f.within
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have t0 : (0:ℝ) < (r-1:ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  have e := degree_center (by omega) hn (label_zero m r G H) H (lastMean r i H) s
  have g : ∑ j, (label m r G H j-s)*(degrees r H j-lastMean r i H) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cap j))
      (sub_nonneg.mpr (degree_range f p ha j).1)
  rw [e] at g
  apply (mul_le_mul_iff_right₀ (div_pos n0 t0)).mp
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ t0.ne',linear]
  linarith only [g]

theorem marked_degree (ha : Final i) (p : Pair (m+1) r G H) :
    let q := markMean m r M G H
    let h := mean (r-1) H
    let v := lastMean r i H
    0 ≤ q ∧ ip (r-1) H (linear m r G H) ≤
      max (((r-1:ℕ):ℝ)*q*(h-v)) (q*(1-h)/(1+xParam m)) := by
  obtain ⟨j,hj⟩ := f.last
  have e := f.at_last (f.ordered p) hj
  have hr := f.hr
  have hn := f.within
  have : NeZero n := ⟨by omega⟩
  have h := f.cut_bounds (label_zero _ _ _ _) e (C := label m r G H 0)
    (fun j _ => f.ordered p (Fin.zero_le j))
  have a := split_center f e H (degree_range f p ha)
  rw [degree_center (by omega) hn (label_zero _ _ _ _)] at a
  exact ⟨h.1,left_end (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n)
    (by exact_mod_cast (show 0 < r-1 by omega) : (0:ℝ)<(r-1:ℕ))
    (endpoints f).1 (endpoints f).2 h.2.2.1 h.2.2.2.1 a rfl⟩

#print axioms first_degree
#print axioms marked_degree
end Erdos1020.Slice.Traces.Low
