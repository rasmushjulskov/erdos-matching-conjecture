import Erdos1020General.PeakSection
import Erdos1020General.BinDelete

/-! Express the parent averages as ordinary insertions and recover the covariance form by double counting. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S Y : Row n} {t : ℕ} {u : Fin n → ℝ} {a : Fin n}

theorem extend_size (ht : 1 ≤ t) (h : t ≤ S.card) (hy : Y ∈ layer (t-1) S) :
    (S \ Y).card = S.card - t + 1 := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [card_sdiff_of_subset sub,sz]; omega

theorem extended (ht : 1 ≤ t) (hy : Y ∈ layer (t-1) S) (hi : a ∈ S \ Y) :
    insert a Y ∈ layer t S := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  obtain ⟨ha,e⟩ := mem_sdiff.mp hi
  exact mem_powersetCard.mpr ⟨insert_subset ha sub,by rw [card_insert_of_notMem e,sz]; omega⟩

theorem parent_eq (ht : 1 ≤ t) (h : t ≤ S.card) (hy : Y ∈ layer (t-1) S)
    (f : Row n → ℝ) :
    parent t S f Y = avg (S \ Y) (fun j => f (insert j Y)) := by
  have cap : 1 + (S.card-t) = (S \ Y).card := by rw [extend_size ht h hy]; omega
  unfold parent
  rw [K,← complement cap,layer,powersetCard_one,K5M2.avg_map]
  apply avg_congr
  intro j hj
  have sub := (mem_powersetCard.mp hy).1
  have e : S \ ((S \ Y) \ {j}) = insert j Y := by
    ext x
    have jS := (mem_sdiff.mp hj).1
    simp only [mem_sdiff,mem_singleton,mem_insert]
    by_cases v : x ∈ S
    · tauto
    have u : x ≠ j := by rintro rfl; contradiction
    have w : x ∉ Y := fun b => v (sub b)
    tauto
  have sz := (mem_powersetCard.mp (extended ht hy hj)).2
  change K t S f ((S \ Y) \ {j}) = f (insert j Y)
  rw [K,e,← sz,layer,powersetCard_self,avg,sum_singleton,card_singleton,Nat.cast_one,div_one]

theorem parent_avg (ht : 1 ≤ t) (h : t ≤ S.card) (f : Row n → ℝ) :
    avg (layer (t-1) S) (parent t S f) = avg (layer t S) f := by
  have i := inside_pair ht h (fun X _ => f X)
  apply Eq.trans _ (Eq.trans i.symm _)
  · exact avg_congr fun Y hy => parent_eq ht h hy f
  apply avg_congr
  intro X hx
  exact avg_const (powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hx).2]; omega)) _

theorem parent_dot (ht : 1 ≤ t) (h : t ≤ S.card) (f g : Row n → ℝ) :
    dot (layer (t-1) S) (parent t S f) g =
      dot (layer t S) (nested (t-1) g) f := by
  have e := inside_pair ht h (fun X Y => g Y*f X)
  simp_rw [avg_mul_right,avg_mul_left] at e
  rw [dot,dot]
  unfold nested
  rw [e]
  exact avg_congr fun Y hy => by rw [parent_eq ht h hy,mul_comm]

def condCov (S Y : Row n) (f g : Row n → ℝ) :=
  pairCov (S \ Y) (fun j => f (insert j Y)) (fun j => g (insert j Y))

theorem grad_avg (ht : 1 ≤ t) (h : t ≤ S.card) (f g : Row n → ℝ) :
    dot (layer t S) (grad t S f) g =
      time S.card t * avg (layer (t-1) S) (fun Y => condCov S Y f g) := by
  rw [grad_form,comm (layer (t-1) S),dot,dot,← parent_avg ht h,← avg_sub]
  congr 1
  apply avg_congr
  intro Y hy
  rw [parent_eq ht h hy,parent_eq ht h hy,parent_eq ht h hy]
  rfl

#print axioms parent_eq
#print axioms parent_avg
#print axioms parent_dot
#print axioms grad_avg
end Erdos1020.Slice.Traces.Peak
