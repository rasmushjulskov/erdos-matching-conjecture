import Erdos1020General.LinkPriceParents

/-! Conditional transport on the free ground set. Sampling an omitted
label and a disjoint r-row in either order gives the exact covariance,
including the linear correction from the parent. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {X Y S : Row n}

theorem point_transport (room : 1+r ≤ S.card) (u : Fin n → ℝ) (f : Row n → ℝ) :
    ((S.card-r:ℕ):ℝ) * avg S (fun i => (u i-avg S u) * avg (layer r (S.erase i)) f) =
      (r:ℝ)*avg S u*avg (layer r S) f - avg (layer r S) (fun X => f X * lin u X) := by
  let c := avg S u
  have he := avg_disj_comm S 1 r (fun I X => (lin u I-c)*f X)
  simp only [avg_mul_left,avg_mul_right] at he
  rw [layer,powersetCard_one,K5M2.avg_map] at he
  change avg S (fun i => (lin u {i}-c) * avg (layer r (S \ {i})) f) =
    avg (layer r S) (fun X => (avg (layer 1 (S \ X)) (fun I => lin u I-c))*f X) at he
  have one (i) : lin u {i} = u i := sum_singleton _ _
  simp only [one,sdiff_singleton_eq_erase] at he
  rw [← avg_mul_left (layer r S),← avg_sub]
  change ((S.card-r:ℕ):ℝ) * avg S (fun i => (u i-c)*avg (layer r (S.erase i)) f) = _
  rw [he,← avg_mul_left]
  refine avg_congr fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have card : (S \ X).card = S.card-r := by rw [card_sdiff_of_subset sub,sz]
  have pos : (0:ℝ) < (S.card-r:ℕ) := by exact_mod_cast (show 0 < S.card-r by omega)
  have ne : (layer 1 (S \ X)).Nonempty := powersetCard_nonempty.mpr (by omega)
  have sum : lin u (S \ X) = lin u S-lin u X := eq_sub_of_add_eq (sum_sdiff sub)
  have e : lin u S = (S.card:ℝ)*avg S u := by
    have h : (0:ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    exact (mul_div_cancel₀ _ h.ne').symm
  change _ * ((avg (layer 1 (S \ X)) fun I => lin u I-c)*f X) = _
  rw [avg_sub,avg_const ne,restricted_lin _ (by omega),card,sum,e,Nat.cast_one]
  rw [Nat.cast_sub (by omega : r ≤ S.card)] at pos ⊢
  unfold c
  field_simp
  ring

theorem insert_K (r : ℕ) (u : Row n → ℝ) (S Y : Row n) (i : Fin n) :
    K r S u (insert i Y) = avg (layer r ((S \ Y).erase i)) u := by
  have e : S \ insert i Y = (S \ Y).erase i := by ext; simp; tauto
  rw [K,e]

theorem point_cov (room : 1+r ≤ S.card) (c : Fin n → ℝ)
    (u : Fin n → ℝ) (f : Row n → ℝ) {v d : ℝ}
    (hu : ∀ i ∈ S, avg (layer r (S.erase i)) f = d-v*u i) :
    ((S.card-r:ℕ):ℝ) * v * pairCov S c u =
      avg (layer r S) (fun X => f X*lin c X)-(r:ℝ)*avg S c*avg (layer r S) f := by
  have e := point_transport room c f
  have h : avg S (fun i => (c i-avg S c)*avg (layer r (S.erase i)) f) =
      -(v*pairCov S c u) := by
    have ne : S.Nonempty := card_pos.mp (by omega)
    rw [avg_congr (fun i hi => congrArg ((c i-avg S c)*·) (hu i hi))]
    simp only [mul_sub,sub_mul,mul_left_comm (c _) v,avg_sub,avg_mul_right,avg_mul_left,
      avg_const ne,pairCov]
    ring
  rw [h] at e
  linarith only [e]

theorem conditional_cov (ht : 1 ≤ r) (room : r ≤ S.card)
    (hy : Y ∈ layer (r-1) S) (L : Fin n → ℝ) (F : Row n → ℝ) :
    condCov S Y (lin L) F = pairCov (S \ Y) L (fun i => F (insert i Y)) := by
  have e : pairCov (S \ Y) (fun i => L i+lin L Y) (fun i => F (insert i Y)) =
      pairCov (S \ Y) L (fun i => F (insert i Y)) := by
    have ne := outside_nonempty ht room hy
    simp only [pairCov,add_mul,avg_add,avg_const ne,avg_mul_left]
    ring
  have q (i) (hi : i ∈ S \ Y) : lin L (insert i Y) = L i + lin L Y :=
    sum_insert (mem_sdiff.mp hi).2
  rw [← e,condCov,pairCov,pairCov,avg_congr q]
  congr 1
  exact avg_congr fun i hi => by rw [q i hi]

#print axioms point_transport
#print axioms point_cov
#print axioms conditional_cov
end Erdos1020.Slice.LinkPrice
