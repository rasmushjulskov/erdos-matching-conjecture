import Erdos1020General.OuterPrices

/-! An unnormalized sum indexed by the actual set of marks. This
representation also works when the fill set is smaller than the population. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open K5M2
variable {s i q : ℕ}

def share (s q : ℕ) (f : Row n → ℝ) (X J : Row n) :=
  if J.card ≤ s then (q.choose (s-J.card):ℝ)*(avg (layer (s-J.card) X) fun Y => f (J ∪ Y)) else 0

def raw (s q : ℕ) (M : Row n) (f : Row n → ℝ) (X : Row n) :=
  ∑ J ∈ M.powerset, share s q f X J

theorem raw_block (s i q : ℕ) (M X : Row n) (f : Row n → ℝ) :
    (∑ J ∈ layer i M, share s q f X J) =
      if i ≤ s then (M.card.choose i:ℝ)*(q.choose (s-i):ℝ)*block s i M f X else 0 := by
  by_cases hi : i ≤ s
  · rw [ite_eq_left hi,block,← card_powersetCard,mul_comm ((M.powersetCard i).card:ℝ),
      mul_assoc,← sum_eq_card_mul_avg,mul_sum]
    exact sum_congr rfl fun J hJ => by rw [share,(mem_powersetCard.mp hJ).2,ite_eq_left hi]
  rw [ite_eq_right hi]
  exact sum_eq_zero fun J hJ => by rw [share,(mem_powersetCard.mp hJ).2,ite_eq_right hi]

theorem raw_hits (M X : Row n) (s q : ℕ) (f : Row n → ℝ) :
    raw s q M f X/(M.card+q).choose s =
    avoid s M.card q * avg (layer s X) f + hits s q M f X := by
  rw [raw,← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 0 M.card)
    (fun J hJ => mem_Icc.mpr ⟨Nat.zero_le _,card_le_card (mem_powerset.mp hJ)⟩)]
  simp only [← powersetCard_eq_filter]
  simp_rw [← show ∀ i, layer i M = M.powersetCard i from fun _ => rfl]
  simp_rw [raw_block]
  rw [← sum_filter]
  have z : ((Icc 0 M.card).filter fun i => i ≤ s) =
      insert 0 (Icc 1 (min s M.card)) := by ext i; simp; omega
  rw [z,sum_insert (by simp),add_div,sum_div]
  congr 1
  · simp [avoid,block,layer,powersetCard_zero,avg]
    ring
  exact sum_congr rfl fun i _ => by rw [chance,div_mul_eq_mul_div]

theorem draw_raw (ht : s ≤ X.card) (M : Row n) (q : ℕ) (f : Row n → ℝ) :
    draw s q M f X =
      1-raw s q M (fun Y => 1-f Y) X/(M.card+q).choose s := by
  rw [raw_hits,avg_sub,avg_const (powersetCard_nonempty.mpr ht),draw,loss]
  ring

theorem raw_insert {a : Fin n} (ha : a ∉ M) (X : Row n) (f : Row n → ℝ) (s q : ℕ) :
    raw s q (insert a M) f X =
    ∑ J ∈ M.powerset, (share s q f X J+share s q f X (insert a J)) := by
  rw [raw,sum_powerset_insert ha,← sum_add_distrib]

#print axioms raw_block
#print axioms raw_hits
#print axioms draw_raw
#print axioms raw_insert
end Erdos1020.Slice.Traces.Outer
