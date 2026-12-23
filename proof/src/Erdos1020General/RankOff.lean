import Erdos1020General.RankIncome

/-! An off-parent can include the inserted coordinate. Separate that event on each of the two layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {Y : Row n} {i : Fin n}

theorem difference_one (hr : 1 ≤ r) (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    ∃ i ∉ Y, X = insert i Y := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have x := (mem_powersetCard.mp hx).2
  obtain ⟨j,h⟩ := card_eq_one.mp (show (X \ Y).card = 1 by
    rw [card_sdiff_of_subset sub]; omega)
  have z : j ∈ X \ Y := by rw [h];simp
  refine ⟨j,(mem_sdiff.mp z).2,?_⟩
  rw [← singleton_union,← h,sdiff_union_of_subset sub]

theorem off_one {t : ℕ} (ht : 1 ≤ t) (out : i ∉ Y)
    {J : Row n → ℝ} (p : ∀ X, 0 ≤ J X ∧ J X ≤ 1) :
    let a := (t:ℝ)/Yᶜ.card
    K t univ J Y ≤ a+(1-a)*K t univ J (insert i Y) := by
  let S := (univ : Row n).erase i
  have hi : i ∉ S := notMem_erase i _
  have sub : Y ⊆ S := subset_erase.mpr ⟨subset_univ _,out⟩
  have hy : Y ∈ layer Y.card S := mem_powersetCard.mpr ⟨sub,rfl⟩
  have n1 : insert i S = univ := insert_erase (mem_univ i)
  have l : S.card+1=n := by
    have h := congrArg card n1
    rwa [card_insert_of_notMem hi,card_univ,Fintype.card_fin] at h
  have e : (S.card:ℝ)+1-Y.card = Yᶜ.card := by
    have w : Y.card ≤ n := by simpa using card_le_univ Y
    rw [card_compl,Fintype.card_fin,Nat.cast_sub w]
    exact congrArg (· - (Y.card:ℝ)) (by exact_mod_cast l : (S.card:ℝ)+1=n)
  have z := K_out hi J ht hy
  dsimp only at z ⊢
  rw [n1,e] at z
  rw [z,K_erase]
  apply add_le_add (le_trans _ (le_refl _)) (le_refl _)
  exact mul_le_of_le_one_right (by positivity) (avg_range fun Z _ => p (insert i Z)).2

variable (f : Frame m r M T)
include f

theorem off_pair (p : Pair (m+1) r G H) (hy : Y ∈ space (r-1) (Fin n))
    (out : i ∉ Y) :
    let U := insert i Y
    let x := xParam m
    let R₀ := remR r
    K r univ (ind G) Y ≤ x+(1-x)*K r univ (ind G) U ∧
    K (r-1) univ H Y ≤ x*R₀+(1-x*R₀)*K (r-1) univ H U := by
  have hr := f.hr
  have hm := f.hm
  have a : (r:ℝ)/Yᶜ.card = xParam m := by rw [outside f hy,Nat.cast_mul,xParam]; field_simp
  have b : ((r-1:ℕ):ℝ)/Yᶜ.card = xParam m*remR r := by
    rw [outside f hy,Nat.cast_mul,xParam,remR,Ordered.Sections.R]
    ring
  have e := off_one (by omega : 1 ≤ r) out (J := ind G)
    (fun X => by unfold ind; split <;> norm_num)
  have d := off_one (by omega : 1 ≤ r-1) out p.range
  dsimp only at e d
  rw [a] at e
  rw [b] at d
  exact ⟨e,d⟩

#print axioms off_one
#print axioms off_pair
end Erdos1020.Slice.Traces.Low
