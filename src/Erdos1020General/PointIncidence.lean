import Erdos1020General.JointMoment

/-! Exact inclusion moments at a single label. The change of sampling
order relates the lower and lifted moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ} {Y : Row n}

def atLabel (i : Fin n) (X : Row n) : ℝ := if i ∈ X then 1 else 0
def site (r : ℕ) (f : Row n → ℝ) (i : Fin n) := ip r f (atLabel i)
def extensions (n r : ℕ) := (n:ℝ)-r+1

theorem atLabel_lin (i : Fin n) : atLabel i = lin (fun j => if j=i then 1 else 0) := by
  ext X
  simp [lin,atLabel]

theorem extensions_pos (hn : r ≤ n) : 0 < extensions n r := by
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hn)) zero_lt_one

theorem Probability.site_range (p : Probability r f) (hn : r ≤ n) (i : Fin n) :
    0 ≤ site r f i ∧ site r f i ≤ (r:ℝ)/n := by
  have t := avg_coord (show r ≤ Fintype.card (Fin n) by simpa) i
  rw [Fintype.card_fin] at t
  refine ⟨div_nonneg (sum_nonneg fun X hx => mul_nonneg (p X hx).1 ?_) (Nat.cast_nonneg _),?_⟩
  · unfold atLabel
    split <;> norm_num
  rw [← t]
  refine avg_mono fun X hx => ?_
  unfold atLabel
  split
  · simpa using (p X hx).2
  simp

theorem site_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    site r f i = (r:ℝ)/n * mean r f + kap n r * coeff r f i := by
  simpa only [site,ip,dot,space,atLabel,mean,Fintype.card_fin] using
    avg_mul_coord hr (show r < Fintype.card (Fin n) by simpa) f i

theorem extend_label (hr : 1 ≤ r) (hn : r ≤ n) (hY : Y.card = r-1) (i : Fin n) :
    extend Y (atLabel i) = atLabel i Y + (1-atLabel i Y)/extensions n r := by
  have h : 1 ≤ Yᶜ.card := by rw [card_compl,Fintype.card_fin,hY]; omega
  have t : (Yᶜ.card:ℝ) = extensions n r := by
    rw [card_compl,Fintype.card_fin,hY,Nat.cast_sub (show r-1 ≤ n by omega),
      Nat.cast_sub hr,Nat.cast_one,extensions]
    ring
  have e : atLabel i Yᶜ = 1-atLabel i Y := by by_cases a : i ∈ Y <;> simp [atLabel,a]
  rw [atLabel_lin,extend_lin h,t,← atLabel_lin,e]

theorem site_lift (hr : 1 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    site r (nested (r-1) H) i = site (r-1) H i +
      (mean (r-1) H - site (r-1) H i)/extensions n r := by
  unfold site
  rw [adj_extend hr hn]
  unfold ip dot mean
  rw [← avg_sub,div_eq_mul_inv,← avg_mul_right,← avg_add]
  refine avg_congr fun Y hy => ?_
  dsimp only
  rw [extend_label hr hn (mem_powersetCard.mp hy).2]
  ring

theorem site_delete (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    JointAvg r (fun X Y => f X * (atLabel i X-atLabel i Y)) = site r f i/r := by
  rw [site,ip,dot,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X hx => ?_
  rw [delete_avg hr (mem_powersetCard.mp hx).2,← div_eq_mul_inv]
  congr 1
  have a {j : Fin n} (hj : j ∈ X) :
      atLabel i X-atLabel i (X.erase j) = if j=i then 1 else 0 := by
    rw [atLabel_lin]
    exact diff_erase (fun z => if z=i then 1 else 0) hj
  rw [sum_congr rfl (fun j hj => congrArg (f X * ·) (a hj))]
  simp [atLabel]

theorem Pair.site_insert (p : Pair k r G H) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    (mean (r-1) H-site (r-1) H i)/extensions n r ≤ site r (ind G) i / r := by
  have eq : JointAvg r (fun X Y => H Y * (atLabel i X-atLabel i Y)) =
      site r (nested (r-1) H) i - site (r-1) H i := by
    rw [show site (r-1) H i = JointAvg r (fun _ Y => H Y * atLabel i Y)
      from (JointAvg.lower hn _).symm]
    simp only [JointAvg,site,ip,dot,nested,mul_sub,avg_sub,avg_mul_right]
  rw [site_lift hr hn,add_sub_cancel_left] at eq
  rw [← eq,← site_delete hr]
  refine JointAvg.mono fun X hx Y hy => ?_
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  have lower : H Y ≤ ind G X := by
    by_cases g : X ∈ G
    · simpa [ind,g] using (p.range Y).2
    have le : H Y ≤ 0 := le_of_not_gt fun h => g
      (completes_superset (G := G) (H := Positives H)
        (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,h⟩) sub
        (by rw [sy,(mem_powersetCard.mp hx).2]; omega))
    simpa [ind,g] using le
  refine mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr ?_)
  by_cases a : i ∈ Y
  · simp [atLabel,a,sub a]
  simp [atLabel,a]
  split <;> norm_num

#print axioms site_lift
#print axioms Pair.site_insert
end Erdos1020.Slice
