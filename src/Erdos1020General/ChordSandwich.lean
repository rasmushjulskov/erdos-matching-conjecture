import Erdos1020General.ChordMixTotal

/-! Upper estimates for M from the constant component, the linear
projection, and the lift correction. Here k is the smaller matching size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem total_decomposition (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    let T := upperTest k r G H
    totalSlack k r G H =
      lowWeight (k+1) r * mean r T * avgSlack k r G H + ip r (D r T) T := by
  let T := upperTest k r G H
  have pos := rate_pos hr hn
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have q := slack_pair hk hr hn G H T
  have e : ip r (upperTest k r G H) (K r univ T) = ip r (K r univ T) T := comm _ _ _
  rw [e,mul_assoc (rate n r)] at q
  have s : rate n r * totalSlack k r G H =
      upWeight k r * mean r T - ip r (K r univ T) T := q
  have u : rate n r * (lowWeight (k+1) r * mean r T * avgSlack k r G H) =
      mean r T * (upWeight k r - mean r T) := by
    unfold avgSlack T
    field_simp
  apply mul_left_cancel₀ pos.ne'
  rw [s,mul_add,u,D_pair hr hn]
  ring

theorem Pair.sandwich (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    mixBound k r (excess r G H) ≤ totalSlack k r G H ∧
    totalSlack k r G H ≤
      lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H +
      lowWeight (k+1) r ^ 2 * energy k r G H + xParam k ^ 2/4 := by
  have h : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size h t pop).2.1
  refine ⟨p.mixed_total hk hr pop ls,?_⟩
  rw [total_decomposition h t hn,← scaled_energy h t hn,add_assoc]
  exact add_le_add_right ((p.blend_prob t k h).first_bound hk hr pop).2.1 _

theorem OnLine.total_upper (p : OnLine (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    let e := excess r G H
    let T := upperTest k r G H
    let h := mean (r-1) H
    totalSlack k r G H ≤ varLimit n k r e h -
      mean r T / rate n r * (lowWeight k r - lowWeight (k+1) r) * (1-e) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pos := rate_pos t hn
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have b := ((p.blend_prob t k a).first_bound hk hr pop).1.trans (p.test_variance (by omega) hn.le)
  dsimp only
  rw [total_decomposition a t hn,p.slack_mean hn.le]
  refine (add_le_add_right b _).trans_eq ?_
  field_simp
  ring

#print axioms total_decomposition
#print axioms Pair.sandwich
#print axioms OnLine.total_upper
end Erdos1020.Slice
