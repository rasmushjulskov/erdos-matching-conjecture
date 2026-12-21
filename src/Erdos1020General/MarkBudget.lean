import Erdos1020General.MarkMono

/-! The exact gap below the point upper bound, including the correction
from the deleted rank. No matching assumption is needed here. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H f : Row n → ℝ}

def pointCap (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  inflation n r * (1-mean r (upperTest m r G H)) / lowWeight (m+1) r -
    inflation n r * lowWeight m r * (1/(r:ℝ)) * (1-mean (r-1) H) * siteScale n r /
      lowWeight (m+1) r

def upperDebit (m r : ℕ) := upWeight m r / lowWeight (m+1) r
def lowerDebit (m r : ℕ) := lowWeight m r * (1-xParam m*(1/(r:ℝ))) / lowWeight (m+1) r
def paidUpper (m r : ℕ) := upWeight m r / upWeight (m+1) r

def missSite (s : ℕ) (f : Row n → ℝ) (i : Fin n) :=
  site s (fun X => 1-f X) i

theorem missSite_eq (hn : r ≤ n) (f : Row n → ℝ) (i : Fin n) :
    missSite r f i = (r:ℝ)/n - site r f i := by
  have t := avg_coord (show r ≤ Fintype.card (Fin n) by simpa) i
  rw [Fintype.card_fin] at t
  unfold missSite site ip dot space atLabel
  simp only [sub_mul,one_mul,avg_sub,t]

theorem missSite_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (r : ℕ) (i : Fin n) :
    0 ≤ missSite r f i :=
  div_nonneg (sum_nonneg fun X _ => mul_nonneg (sub_nonneg.mpr (rf X).2)
    (by unfold atLabel; split <;> norm_num)) (Nat.cast_nonneg _)

theorem debit_pos (hm : 2 ≤ m) (hr : 2 ≤ r) :
    0 < upperDebit m r ∧ 0 < lowerDebit m r ∧ 0 < paidUpper m r := by
  have k : 2 ≤ m+1 := by omega
  have v := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ r by exact_mod_cast hr)) (x_pos hm).le
  have d : 0 < 1-xParam m*(1/(r:ℝ)) := by linarith only [v,x_half hm]
  exact ⟨div_pos (up_pos hm hr) (low_pos k hr),
    div_pos (mul_pos (low_pos hm hr) d) (low_pos k hr),
    div_pos (up_pos hm hr) (up_pos k hr)⟩

theorem debit_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    paidUpper m r * price (m+1) r = upperDebit m r := by
  rw [paidUpper,price,upperDebit,div_mul_div_cancel₀ (up_pos (show 2 ≤ m+1 by omega) hr).ne']

theorem Frame.ext_eq (p : Frame m r M T) :
    extensions n r = (m:ℝ)*r := by
  have hr := p.hr
  have h := p.ground
  rw [Nat.succ_mul] at h
  have t : n+1=m*r+r := by omega
  have e : (n:ℝ)+1=(m:ℝ)*r+r := by exact_mod_cast t
  unfold extensions
  linarith only [e]

theorem cap_difference (hr : 1 ≤ r) (hn : r < n)
    (m : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    kap n r*(pointCap m r G H-label m r G H i) =
      ((r:ℝ)/n-site r (upperTest m r G H) i-lowWeight m r*(1-mean (r-1) H)/extensions n r)
        /lowWeight (m+1) r := by
  have u : 0 < n := by omega
  have v : 0 < (r:ℝ)/n := by positivity
  rw [pointCap,label_formula hr hn]
  dsimp only [siteMean]
  rw [← sub_div,← sub_div,← mul_div_assoc]
  congr 1
  have e := inflate_kap hr hn
  have b : (r:ℝ)/n*(1/r)*siteScale n r = 1/extensions n r := by
    unfold siteScale
    field_simp
  have t := congrArg (· * (site r (upperTest m r G H) i / ((r:ℝ)/n))) e
  rw [mul_div_cancel₀ _ v.ne'] at t
  rw [← e] at b
  linear_combination e - t - lowWeight m r*(1-mean (r-1) H)*b

theorem Frame.point_budget (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    kap n r*(pointCap m r G H-label m r G H i) =
      upperDebit m r * missSite r (ind G) i + lowerDebit m r * missSite (r-1) H i := by
  have h := p.hr
  have q := (off_size p.hm (by omega) p.ground).2.1
  have r1 : 1 ≤ r := by omega
  have pos := extensions_pos q.le
  have nz : 0 < n := by omega
  have e : xParam m*(1/(r:ℝ)) = 1/extensions n r := by
    rw [p.ext_eq,xParam,one_div,one_div,one_div,mul_inv]
  rw [cap_difference r1 q,upperDebit,lowerDebit,e,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,site_test,site_lift r1 q.le,missSite_eq q.le,missSite_eq (by omega : r-1 ≤ n),
    Nat.cast_sub r1,Nat.cast_one,upWeight]
  congr 1
  field_simp
  unfold extensions
  ring

#print axioms debit_eq
#print axioms cap_difference
#print axioms Frame.point_budget
end Erdos1020.Slice.Traces
