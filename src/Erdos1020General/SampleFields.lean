import Erdos1020General.SampleLaw

/-! Disjoint power expectations against U or J. In the covariance the
entire term with no local factors may be dropped before division by
the first disjoint rate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n m r : ℕ} {M T : Row n}

theorem centre (hn : r ≤ n) (f g : Row n → ℝ) (a b : ℝ) :
    cov r f (fun X => (g X-a)/b) = (ip r g f - mean r g * mean r f)/b := by
  have he : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; exact hn)
  rw [cov,ip,comm _ f,ip]
  simp only [mean,dot,div_eq_mul_inv,sub_mul,mul_right_comm _ b⁻¹,
    avg_mul_right,avg_mul_left,avg_sub,avg_const he]
  ring

theorem D_cov (hr : 2 ≤ r) (hn : 2*r ≤ n) (f g : Row n → ℝ) (a : ℝ) :
    ip r (D r f) g = -cov r f (fun X => (K r univ g X-a)/rate n r) := by
  have h : mean r (K r univ g) = mean r g :=
    avg_disj_marginal _ _ _ (by rw [card_univ,Fintype.card_fin]; omega) _
  rw [D_symmetric hr (by omega),centre (by omega),h,← neg_div,eq_div_iff
    (rate_pos hr (by omega : r < n)).ne',mul_comm, D_pair hr (by omega)]
  ring

def offMoment (r : ℕ) (c : Fin n → ℝ) (q : List ℕ) (X : Row n) :=
  draw r (n-r) (fun d => power c d univ - power c d X) q

def shiftedOff (r : ℕ) (c : Fin n → ℝ) (q : List ℕ) (X : Row n) :=
  (offMoment r c q X - draw r (n-r) (fun d => power c d univ) q) / rate n r

theorem D_sample (hr : 2 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) (c : Fin n → ℝ) (q : List ℕ) :
    ip r (D r f) (monomial c q) = -cov r f (shiftedOff r c q) := by
  let a := draw r (n-r) (fun d => power c d univ) q
  have h : Same r (fun X => (K r univ (monomial c q) X - a)/rate n r) (shiftedOff r c q) := by
    intro X hx
    have sz := (mem_powersetCard.mp hx).2
    have v : r ≤ (univ \ X).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sz]; omega
    dsimp only
    rw [off _ _ c q (subset_univ _) v,card_univ,Fintype.card_fin,sz]
    rfl
  rw [D_cov hr hn _ _ a,cov,cov,h.mean,Same.ip (f := f) (f' := f) (fun _ _ => rfl) h]

theorem field_U (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (c : Fin n → ℝ) (q : List ℕ) :
    ip r (slack m r G H) (monomial c q) =
      avgSlack m r G H * mean r (monomial c q) -
        cov r (upperTest m r G H) (shiftedOff r c q)/lowWeight (m+1) r := by
  have hr := p.hr
  have hm := p.hm
  have e := D_sample (by omega) p.room_all (upperTest m r G H) c q
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  unfold ip dot at e
  simp_rw [D_test p.hm (show 2 ≤ r by omega),mul_assoc,sub_mul,avg_mul_left,avg_sub,avg_mul_left] at e
  apply mul_left_cancel₀ b.ne'
  rw [mul_sub,mul_div_cancel₀ _ b.ne']
  unfold ip dot mean
  linarith only [e]

theorem field_J (p : Frame m r M T) (H : Row n → ℝ) (c : Fin n → ℝ) (q : List ℕ) :
    ip r (secondField r H) (monomial c q) =
      -cov r (nested (r-1) H) (shiftedOff r c q) := by
  have hr := p.hr
  rw [second_eq p.within.le,D_sample (by omega) p.room_all]

#print axioms D_sample
#print axioms field_U
#print axioms field_J
end Erdos1020.Slice.Traces.Sampling
