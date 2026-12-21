import Erdos1020General.TraceSwing

/-! First and second refusal moments from the line joining one and m
failures. A lower weight may be fractional. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m s t a j d : ℕ} {M T X : Row n} {G : Family n} {f : Row n → ℝ} {c : ℝ}

theorem secant_power {u z l v : ℝ} (hd : d=1 ∨ d=2)
    (u0 : 0 ≤ u) (l0 : 0 ≤ l) (v0 : 0 ≤ v) (sz : l+v=1)
    (h : u ≤ l*z+v) : u^d ≤ l*z^d+v := by
  rcases hd with rfl | rfl
  · simpa only [pow_one] using h
  have p := mul_nonneg (mul_nonneg l0 v0) (sq_nonneg (z-1))
  refine (pow_le_pow_left₀ u0 h 2).trans ?_
  linarith only [p,congrArg (· * (l*z^2+v)) sz]

theorem response_power (hm : 2 ≤ m) (room : m-1+j ≤ q)
    (hd : d=1 ∨ d=2) (ha : a ≤ m)
    (upper : endpoint q j (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c) :
    response q m j a ^ d ≤ ((m:ℝ)-a)*c := by
  rcases ha.eq_or_lt with rfl | lt
  · rw [response,ite_eq_left rfl,sub_self,zero_mul,zero_pow (by omega : d ≠ 0)]
  have l : a ≤ m-1 := by omega
  have p : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have v := response_line l room (show m-1 < m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at v
  let r := (a:ℝ)/(m-1)
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_one p).mpr (by
    linarith only [show (a:ℝ)+1 ≤ m by exact_mod_cast lt])
  have e : r*((m:ℝ)-1)=a := div_mul_cancel₀ _ p.ne'
  have h : response q m j a ≤ r*endpoint q j (m-1) + (1-r) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [v,e,congrArg (· * endpoint q j (m-1)) e]
  have z := secant_power hd (response_bounds _ _ _ _).1 r0 (sub_nonneg.mpr r1) (by ring) h
  linarith only [z,mul_le_mul_of_nonneg_left upper r0,
    mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr r1),congrArg (· * c) e]

theorem refusal_bound (hm : 2 ≤ m) (t : ℕ) (sz : M.card=m)
    (room : m-1+X.card ≤ m*t-1) (hd : d=1 ∨ d=2)
    (upper : endpoint (m*t-1) X.card (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c)
    (df : ∀ Y, f Y ≤ ind G Y) :
    refusal m t M G X ^ d ≤ (m:ℝ)*c*failed M f X := by
  have ne : 0 < (m:ℝ) := by positivity
  have v : (accepts M G X).card ≤ m := (card_filter_le _ _).trans_eq sz
  have g : failed M (ind G) X ≤ failed M f X :=
    avg_mono fun i _ => sub_le_sub_left (df _) _
  have c0 : 0 ≤ c := le_of_mul_le_mul_left (by rw [mul_zero]; linarith only [lower]) ne
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (m:ℝ)*c))
  rw [failed_ind (by omega),refusal,exclude,sz]
  refine (response_power hm room hd v upper lower).trans_eq ?_
  field_simp

theorem refusal_moment (hm : 2 ≤ m) (t : ℕ) (sz : M.card=m)
    (room : m-1+(s-1) ≤ m*t-1) (hd : d=1 ∨ d=2)
    (upper : endpoint (m*t-1) (s-1) (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c)
    (df : ∀ Y, f Y ≤ ind G Y) (T : Row n) :
    avg (layer (s-1) T) (fun X => refusal m t M G X ^ d) ≤ (m:ℝ)*c*single s M f T := by
  rw [single_mean,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have eq := (mem_powersetCard.mp hx).2
  exact refusal_bound hm t sz (by omega) hd (by rw [eq]; exact upper) lower df

#print axioms response_power
#print axioms refusal_moment
end Erdos1020.Slice.Traces
