import Erdos1020General.ChordOutside

/-! Conditional expectations off a lower row. The sampled singleton can
be drawn before or after a disjoint upper row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}

def extend (Y : Row n) (f : Row n → ℝ) :=
  avg (layer 1 Yᶜ) (fun I => f (Y ∪ I))

def secondField (r : ℕ) (H : Row n → ℝ) (X : Row n) :=
  (mean (r-1) H - K r univ (nested (r-1) H) X) / rate n r

def LowerLocalizes (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ Y, 0 < H Y →
    1/(k:ℝ) / (rate n r * lowWeight (k+1) r) *
      (upWeight k r - mean (r-1) H + rate n r * extend Y (secondField r H))
        ≤ extend Y (slack k r G H)

theorem outside_union (Y I : Row n) : univ \ (Y ∪ I) = Yᶜ \ I := by
  ext x
  simp [not_or]

theorem extend_K (h : 1+r ≤ Yᶜ.card) (f : Row n → ℝ) :
    extend Y (K r univ f) = K r univ f Y := by
  unfold extend K
  simp_rw [outside_union]
  exact avg_disj_marginal Yᶜ 1 r h f

theorem extend_affine (h : 1+r ≤ Yᶜ.card) (f : Row n → ℝ) (a b : ℝ) :
    extend Y (fun X => (a - K r univ f X)/b) = (a - K r univ f Y)/b := by
  rw [← extend_K h f]
  unfold extend
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by omega)
  simp_rw [div_eq_mul_inv]
  rw [avg_mul_right,avg_sub,avg_const ne]

theorem Pair.off_size_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (hy : 0 < H Y) : Yᶜ.card = k*r ∧ 1+r ≤ Yᶜ.card := by
  have card : Y.card = r-1 := p.pos_uniform Y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  rw [card_compl,Fintype.card_fin,card,pop,Nat.succ_mul]
  have : 1+r ≤ k*r := by nlinarith
  omega

theorem Pair.lower_localizes (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : LowerLocalizes k r G H := by
  intro Y hy
  have room := (p.off_size_lower hk hr pop hy).2
  have c : r ≤ Yᶜ.card := by omega
  have pos := rate_pos hr (off_size hk hr pop).2.1
  have lb := low_pos (by omega : 2 ≤ k+1) hr
  have h := p.off_lower hk hr pop ls Y hy
  unfold LowerBound at h
  unfold secondField slack
  rw [extend_affine room,extend_affine room,K_test c,K_nested (S := univ) (X := Y) c,
    mul_div_cancel₀ _ pos.ne',div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right (mul_pos pos lb)).mpr (by linarith only [h])

theorem weighted_extend (room : 1+r ≤ Yᶜ.card) (u : Fin n → ℝ) (f : Row n → ℝ) :
    (avg (layer 1 Yᶜ) fun I => lin u I * K r univ f (Y ∪ I)) =
      avg (layer r Yᶜ) (fun Z => f Z * ((lin u Yᶜ - lin u Z) / (Yᶜ.card-r:ℕ))) := by
  have e := avg_disj_comm Yᶜ 1 r (fun I Z => lin u I * f Z)
  simp only [avg_mul_left,avg_mul_right] at e
  unfold K
  simp_rw [outside_union]
  rw [e]
  apply avg_congr
  intro Z hZ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hZ
  have card : (Yᶜ \ Z).card = Yᶜ.card-r := by rw [card_sdiff_of_subset sub,sz]
  have big : 1 ≤ (Yᶜ \ Z).card := by omega
  have sum : lin u (Yᶜ \ Z) = lin u Yᶜ - lin u Z := by
    exact eq_sub_of_add_eq (sum_sdiff sub)
  rw [EMC.Spec.restricted_lin _ big, card,sum, Nat.cast_one]
  ring

#print axioms Pair.lower_localizes
#print axioms weighted_extend
end Erdos1020.Slice
