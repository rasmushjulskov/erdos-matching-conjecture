import Erdos1020General.TraceShift

/-! Correlation inequalities on a uniform layer of an arbitrary subpopulation.
We condition on its smallest point and couple the conditional means by deletion. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r t : ℕ} {S T : Row n} {f g : Row n → ℝ} {a : Fin n}

def Left (S : Row n) (f : Row n → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → ∀ Z ⊆ S, i ∉ Z → j ∉ Z →
    f (insert j Z) ≤ f (insert i Z)

def Positive (S : Row n) (r : ℕ) :=
  ∀ f g : Row n → ℝ, Left S f → Left S g →
    avg (layer r S) f * avg (layer r S) g ≤
      avg (layer r S) (fun Z => f Z * g Z)

def Complementary (S : Row n) (r t : ℕ) :=
  ∀ f g : Row n → ℝ, Decreasing f → Decreasing g →
    avg (layer r S) (fun Z => f Z * g (S \ Z)) ≤
      avg (layer r S) f * avg (layer t S) g

theorem Left.restrict (h : Left S f) (ht : T ⊆ S) : Left T f :=
  fun i hi j hj lt Z hz => h i (ht hi) j (ht hj) lt Z (hz.trans ht)

theorem Left.insertFirst (h : Left S f) (ht : T ⊆ S) (ha : a ∈ S) (off : a ∉ T) :
    Left T (fun Z => f (insert a Z)) := by
  intro i hi j hj lt Z hz ui uj
  have ia : i ≠ a := by rintro rfl; exact off hi
  have ja : j ≠ a := by rintro rfl; exact off hj
  dsimp only
  rw [insert_comm a,insert_comm a]
  exact h i (ht hi) j (ht hj) lt _ (insert_subset ha (hz.trans ht))
    (by simp [ia,ui]) (by simp [ja,uj])

theorem Left.sites (h : Left (insert a T) f) (early : ∀ j ∈ T, a < j)
    (hr : 1 ≤ r) (ht : r ≤ T.card) :
    avg (layer r T) f ≤ avg (layer (r-1) T) (fun Z => f (insert a Z)) := by
  rw [← avg_inc_marginal ht (Nat.sub_le r 1)]
  refine avg_mono fun W hw => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hw
  have ne : (layer (r-1) W).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (f W)]
  refine avg_mono fun Z hz => ?_
  obtain ⟨zw,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨j,hj,jn,e⟩ := Traces.one_more zw (by omega)
  have no : a ∉ Z := fun z => lt_irrefl a (early a (sub (zw z)))
  rw [← e]
  exact h a (mem_insert_self _ _) j (mem_insert_of_mem (sub hj)) (early j (sub hj)) Z
    ((zw.trans sub).trans (subset_insert _ _)) no jn

theorem mix {p u v x y a b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v)
    (ha : u*v ≤ a) (hb : x*y ≤ b) :
    (p*u+(1-p)*x)*(p*v+(1-p)*y) ≤ p*a+(1-p)*b := by
  linarith only [mul_le_mul_of_nonneg_left ha p0,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p1),
    mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

theorem combine (off : a ∉ T) (early : ∀ j ∈ T, a < j) (hr : 1 ≤ r) (ht : r ≤ T.card)
    (small : Positive T (r-1)) (large : Positive T r) :
    Positive (insert a T) r := by
  intro f g hf hg
  rw [avg_insert T a off r hr,avg_insert T a off r hr,avg_insert T a off r hr]
  have lt : (r:ℝ) ≤ T.card+1 := by exact_mod_cast (show r ≤ T.card + 1 by omega)
  have sub := subset_insert a T
  have ha := mem_insert_self a T
  exact mix (by positivity) ((div_le_one (by positivity)).mpr lt)
    (hf.sites early hr ht) (hg.sites early hr ht)
    (small _ _ (hf.insertFirst sub ha off) (hg.insertFirst sub ha off))
    (large _ _ (hf.restrict sub) (hg.restrict sub))

theorem positive (S : Row n) (r : ℕ) (hr : r ≤ S.card) : Positive S r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : r = 0
    · subst r
      intro f g _ _
      simp [avg,layer]
    by_cases top : r = S.card
    · subst r
      intro f g _ _
      simp [avg,layer]
    have ne : S.Nonempty := card_pos.mp (by omega)
    let i := S.min' ne
    have mem : i ∈ S := S.min'_mem ne
    have early (j) (hj : j ∈ S.erase i) : i < j :=
      lt_of_le_of_ne (S.min'_le j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
    have e := card_erase_of_mem mem
    have ss := erase_ssubset mem
    have a := combine (notMem_erase i S) early (show 1 ≤ r by omega) (by omega)
      (ih _ ss _ (by omega)) (ih _ ss _ (by omega))
    rwa [insert_erase mem] at a

theorem left_compl (S : Row n) (d : Decreasing g) :
    Left S (fun Z => 1-g (S \ Z)) := by
  intro i hi j hj lt Z _ ui uj
  have eq {a b : Fin n} (hb : b ∈ S) (ub : b ∉ Z) (nab : a ≠ b) :
      S \ insert a Z = insert b (((S \ Z).erase a).erase b) := by
    ext x
    by_cases h : x = b
    · subst x
      simp [hb,ub,nab.symm]
    simp [h,and_left_comm]
  dsimp only
  rw [eq hi ui lt.ne',eq hj uj lt.ne,erase_right_comm]
  exact sub_le_sub_left (d.compare lt (by simp) (by simp)) 1

theorem complementary (sz : r+t = S.card) : Complementary S r t := by
  intro f g hf hg
  have hf' : Left S f := fun _ _ _ _ lt _ _ => hf.compare lt
  have ne : (layer r S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h := positive S r (by omega) _ _ hf' (left_compl S hg)
  simp_rw [mul_sub,mul_one] at h
  rw [avg_sub,avg_const ne,complement sz g,avg_sub] at h
  linarith only [h]

#print axioms positive
#print axioms complementary
end Erdos1020.Slice.Ordered
