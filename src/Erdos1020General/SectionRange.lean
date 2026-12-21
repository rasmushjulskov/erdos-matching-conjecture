import Erdos1020General.SectionLast
import Erdos1020General.BaseFields
import Erdos1020General.ChordSandwich

/-! Sharpen the positive end of the higher spectral interval, and
retain the spectral square on the full upper layer. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces

theorem upper_endpoint (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    hi r (n-r) ≤ lo r (n-r) * xParam k := by
  apply mul_le_mul_of_nonneg_left _ (lo_nonneg _ _)
  have e := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).1
  have large := Nat.mul_le_mul_right r hk
  have m2 : k*(r-2) = k*r-k*2 := Nat.mul_sub _ _ _
  rw [e,Nat.sub_sub]
  exact lo_x (by omega : 2 ≤ k)
    (show k*((r-1)-1) ≤ (k*r-2)-1 by rw [Nat.sub_sub,show 1+1=2 from rfl,m2]; omega)

theorem enlarge {a b d R W Z : ℝ} (h : Band a b R W Z)
    (hb : b ≤ d) (hr : 0 ≤ R) : Band a d R W Z := by
  exact ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right hb hr),by
    linarith only [h.2.2,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.1)]⟩

theorem projected_range (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) :
    let l := linearGram r f f
    let c := lo r (n-r)
    Band c (c*xParam k) (cov r f f-l) (ip r (D r f) f-l) (ip r (D r f) (D r f)-l) := by
  have h := off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop
  exact enlarge (projected_fin hr h.2.2 f) (upper_endpoint hk hr pop)
    (sub_nonneg.mpr (linear_size (by omega) h.2.1 f).2)

theorem all_square (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (f : Row n → ℝ) :
    let c := lo r (n-r)
    ip r (D r f) (D r f) ≤ (1-c) * ip r (D r f) f + c * cov r f f := by
  have h := off_size hk (by omega : 2 ≤ r) pop
  have lt : hi r (n-r) ≤ 1 :=
    (hi_le_lo hr (by omega)).trans ((lo_bound hk hr pop).trans ((x_half hk).trans (by norm_num)))
  have sq := enlarge (projected_fin hr h.2.2 f) lt
    (sub_nonneg.mpr (linear_size (by omega) h.2.1 f).2)
  dsimp only
  linarith only [sq.2.2]

theorem D_gap (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    D r (upperTest k r G H) X =
      D r (nested (r-1) H) X + upWeight k r * D r (gapField r G H) X := by
  rw [split_test]
  simp only [D,mean,K,avg_add,avg_mul_left]
  ring

theorem gap_ip (hk : 2 ≤ k) (hr : 2 ≤ r) (G : Family n) (H f : Row n → ℝ) :
    ip r (D r (nested (r-1) H)) f =
      lowWeight (k+1) r * (ip r f (slack k r G H)-avgSlack k r G H*mean r f) -
      upWeight k r * ip r (D r (gapField r G H)) f := by
  have e : ip r (D r (upperTest k r G H)) f =
      lowWeight (k+1) r * (ip r f (slack k r G H)-avgSlack k r G H*mean r f) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_mul_left]
    refine avg_congr fun X _ => ?_
    rw [D_test hk hr]
    ring
  rw [← e]
  have h : D r (upperTest k r G H) = fun X =>
      D r (nested (r-1) H) X + upWeight k r * D r (gapField r G H) X := funext (D_gap _ _ _ _)
  rw [h,ip,ip,ip,EMC.Spec.add,scale,add_sub_cancel_right]

#print axioms upper_endpoint
#print axioms projected_range
#print axioms all_square
#print axioms gap_ip
end Erdos1020.Slice.Ordered.Sections
