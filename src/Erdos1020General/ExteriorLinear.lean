import Erdos1020General.ExteriorFourth

/-! A pointwise bound on a link determines a fourth moment bound for
the first projection. We use exactly the same projection as the band. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {f g : Row n → ℝ} {a : ℝ}

theorem gram_eq (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = ip r (linPart r f) g := by
  have room : r < Fintype.card (Fin n) := by simpa
  have v := ((van_rest hr room g).lin_mul (coeff r f)).mean (by decide)
  have e := avg_lin room.le (sum_coeff r f)
  simp only [rest,sub_mul,avg_sub,avg_mul_left,linPart,e,mul_zero,sub_zero] at v
  rw [linearGram,ip,ip,comm _ _ g,comm _ (linPart r f) (linPart r g)]
  exact (sub_eq_zero.mp v).symm

theorem gram_variance (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    linearGram r f f = variance r (coeff r f) := by
  simp only [linearGram,ip,dot,linPart,variance_eq hr hn (sum_coeff r f),mean,sq]

theorem coeff_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    coeff r f i = inflation n r * (siteMean r f i - mean r f) := by
  have z : 0 < n := by omega
  have a := inflation_pos hr hn
  have b := kap_pos_nat hr hn
  rw [siteMean,site_eq hr hn,← inflate_kap hr hn]
  field_simp
  ring

theorem inflation_le (hn : r < n) (s : rate n r ≤ 3/29) :
    inflation n r ≤ 32/29 := by
  have lt : (r:ℝ) < n := by exact_mod_cast hn
  rw [rate,Nat.cast_sub hn.le,div_le_iff₀ (by linarith)] at s
  rw [inflation,div_le_iff₀ (by linarith)]
  linarith only [s]

theorem coeff_bound (hr : 1 ≤ r) (hn : r < n) (s : rate n r ≤ 3/29)
    (p : Probability r f) (link : ∀ i, siteMean r f i ≤ 7/3*mean r f) (i : Fin n) :
    |coeff r f i| ≤ 3/2*mean r f := by
  have h := p.mean_range.1
  have a := (siteMean_range p hr hn.le i).1
  have d := link i
  rw [coeff_eq hr hn,abs_mul,abs_of_pos (inflation_pos hr hn)]
  have l : |siteMean r f i - mean r f| ≤ 4/3*mean r f :=
    abs_le.mpr ⟨by linarith only [h,a],by linarith only [d]⟩
  exact (mul_le_mul (inflation_le hn s) l (abs_nonneg _) (by norm_num)).trans
    (by linarith only [h])

theorem centered_square (hr : 3 ≤ r) (hn : 5*r ≤ n) (s : rate n r ≤ 3/29)
    (p : Probability r f) (link : ∀ i, siteMean r f i ≤ 7/3*mean r f) :
    let v := linearGram r f f
    let u := fun X => linPart r f X ^ 2 - v
    ip r u u ≤ 2*v^2 + 9/4*(mean r f)^2*v := by
  have t : 1 ≤ r := by omega
  have l : r < n := by omega
  have b := sharp_fourth hr hn (sum_coeff r f) (coeff_bound t l s p link)
  rw [← gram_variance t l] at b
  let v := linearGram r f f
  let L := linPart r f
  have id : ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) =
      mean r (fun X => L X ^ 4) - 2*v*ip r L L + v^2 := by
    have ne : (space r (Fin n)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
    simp only [ip,dot,mean]
    rw [← avg_mul_left,← avg_sub,← avg_const ne (v^2),← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change mean r (fun X => L X ^ 4) ≤ 3*v^2 + (3/2*mean r f)^2*v at b
  change ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) ≤ 2*v^2+9/4*mean r f^2*v
  rw [id,show ip r L L = v from rfl]
  linarith only [b]

#print axioms gram_eq
#print axioms centered_square
end Erdos1020.Slice.Exterior
