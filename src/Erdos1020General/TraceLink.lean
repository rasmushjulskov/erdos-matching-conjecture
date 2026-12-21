import Erdos1020General.TraceCondition

/-! The link estimate required for the fourth moment. The only remaining
combinatorial input here is the inequality for the selector on m+1 roles. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i : Fin n}

def penalty (k t : ℕ) := (1-failure k t)/failure k t

def SelectedLinks (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  ∀ i ∈ T, (1-lowerFail (m+1) (r-1))*link r (ind G) T i +
    lowerFail (m+1) (r-1)*link (r-1) H T i ≤
    (1-lowerFail (m+1) (r-1))*(penalty (m+1) (r-1)*single r M (ind G) (T.erase i) +
      single (r-1) M H (T.erase i))

theorem penalty_cap (hm : 1 ≤ m) (hr : 3 ≤ r) :
    penalty (m+1) (r-1)*(1-1/(r:ℝ)) ≤ 2 := by
  have inv := Weights.inv_D_upper hm (by omega : 2 ≤ r-1)
  have f := failure_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r-1)
  have a : (3:ℝ) ≤ r := by exact_mod_cast hr
  have b : 0 < (r:ℝ)-1-1 := by linarith
  have u : 0 < (r:ℝ)-1 := by linarith
  rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] at inv
  have t : 1/((r:ℝ)-1-1) ≤ 2/((r:ℝ)-1) :=
    (div_le_div_iff₀ b u).mpr (by linarith)
  have c : penalty (m+1) (r-1) ≤ 2+2/((r:ℝ)-1) := by
    rw [penalty,sub_div,div_self f.ne']
    linarith only [inv,t]
  refine (mul_le_mul_of_nonneg_right c (le_trans (by norm_num) (denom hr))).trans_eq ?_
  field_simp
  ring

theorem penalty_price (hm : 1 ≤ m) (hr : 3 ≤ r) :
    (1-lowerFail (m+1) r)*penalty (m+1) (r-1) ≤ 2*(price (m+1) r*lowerFail (m+1) r) := by
  have b : 2 ≤ m+1 := by omega
  have t : 2 ≤ r := by omega
  have s := mul_le_mul_of_nonneg_right (penalty_cap hm hr)
    (mul_nonneg (price_pos b t).le (lower_pos b t).le)
  rw [← price_eq b t,fail_eq b t]
  linarith only [s]

theorem reweight {a b u v w : ℝ} (lt : b < 1) (le : a ≤ b) (p : 0 ≤ v)
    (h : (1-b)*u+b*v ≤ (1-b)*w) : (1-a)*u+a*v ≤ (1-a)*w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (le.trans lt.le)),
    mul_le_mul_of_nonneg_right le p]

theorem Frame.site_cap (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (sel : SelectedLinks m r M T G H) (hi : i ∈ T) :
    (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*link (r-1) H T i ≤ 2*(1+xParam m)*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have pos : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  have s := reweight (lower_lt k t) (lower_mono k t (Nat.sub_le r 1)) pos (sel _ hi)
  have b := lower_third k (by omega : 2 ≤ r)
  have h : 1-lowerFail (m+1) r ≤ 2*lowerFail (m+1) r := by linarith only [b]
  have z : 0 ≤ single r M (ind G) (T.erase i) := (block_range (ind_range _) _ _ _ _).1
  have v : 0 ≤ single (r-1) M H (T.erase i) := (block_range o.range _ _ _ _).1
  exact s.trans (by linarith only [p.omit_price o hi,mul_le_mul_of_nonneg_right h v,
    mul_le_mul_of_nonneg_right (penalty_price (by omega : 1 ≤ m) hr) z])

theorem Frame.links (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hm : 15 ≤ m) (sel : SelectedLinks m r M T G H) : Links m r G H T := by
  intro i hi
  have hr := p.hr
  have x := x_pos (by omega : 2 ≤ m)
  have a := lower_cap (show 15 ≤ m+1 by omega) hr
  have b : dropRate m r ≤ 16/45 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [inv15 hm,show (3:ℝ) ≤ r by exact_mod_cast hr])
  have u := mul_le_mul a b (by unfold dropRate; positivity) (by norm_num)
  have v : 2*(1+xParam m)+lowerFail (m+1) r*dropRate m r ≤ 7/3 := by
    linarith only [inv15 hm,u]
  have w := (avg_range (S := layer (r-1) T) fun X _ => o.range X).1.trans (p.mass_floor o.toPair)
  linarith only [p.site_cap o sel hi,p.relax_link o.toPair hi,mul_le_mul_of_nonneg_right v w]

#print axioms penalty_price
#print axioms Frame.site_cap
#print axioms Frame.links
end Erdos1020.Slice.Traces
