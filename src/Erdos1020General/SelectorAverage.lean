import Erdos1020General.SelectorCount
import Mathlib.Tactic.FieldSimp

/-! Average the two-layer chord over all injective assignments of sites.
The resulting inequality has cleared layer normalizations. -/

namespace Erdos1020.Selector
open Finset Twin
variable {q k d : ℕ}

open scoped Classical in
noncomputable def good (A : Roles q k) (t : Bool) (X : Finset (Fin q)) :
    Finset (Fin k) := univ.filter fun i => A i (liftEdge t X)

noncomputable def miss (A : Roles q k) (t : Bool) (X : Finset (Fin q)) : ℚ :=
  if (good A t X).card = k then 0
  else ((q-X.card).choose (good A t X).card : ℚ) / q.choose (good A t X).card

def AverageBound (q k d : ℕ) (A : Roles q k) : Prop :=
  (q.choose d : ℚ) * (q-(k-1)).choose (d+1) ≤
    (∑ X ∈ layer q (d+1), miss A false X) * star q (k-1) d +
    (∑ X ∈ layer q d, miss A true X) * (q-(k-1)).choose (d+1)

private lemma full (A : Roles q k) (t : Bool) (X : Finset (Fin q)) :
    (good A t X).card = k ↔ ∀ i, A i (liftEdge t X) := by
  classical
  have e := card_eq_iff_eq_univ (good A t X)
  rw [Fintype.card_fin] at e
  rw [e]
  simp [good,eq_univ_iff_forall]

private lemma off (A : Roles q k) (t : Bool) (X : Finset (Fin q)) (z : Fin k ↪ Fin q)
    (size : (liftEdge t X).card = d+1) :
    X ∉ part (selected d A (site z)) t ↔
      (good A t X).card ≠ k ∧ Disjoint ((good A t X).map z) X := by
  classical
  rw [mem_part,mem_selected,and_iff_right size,accepts,not_or,← full]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply disjoint_left.mpr
    intro x hx inX
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact h ⟨i,old.mpr inX,(mem_filter.mp hi).2⟩
  rintro dis ⟨i,hit,test⟩
  exact disjoint_left.mp dis (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,test⟩,rfl⟩) (old.mp hit)

/-- The miss cost is exact for every row, including those accepted by
every role. Only the ordinary points of a row are used. -/
theorem per_row (hk : k ≤ q) (A : Roles q k) (t : Bool) (X : Finset (Fin q))
    (size : (liftEdge t X).card = d+1) :
    (∑ z : Fin k ↪ Fin q, if X ∉ part (selected d A (site z)) t then (1:ℚ) else 0) =
      Fintype.card (Fin k ↪ Fin q) * miss A t X := by
  classical
  rw [sum_boole,miss]
  split_ifs with h
  · have all (z : Fin k ↪ Fin q) : X ∈ part (selected d A (site z)) t :=
      mem_part.mpr (mem_selected.mpr ⟨size,.inl ((full _ _ _).mp h)⟩)
    simp only [all,not_true_eq_false,filter_false,card_empty,Nat.cast_zero,mul_zero]
  have e : univ.filter (fun z : Fin k ↪ Fin q => X ∉ part (selected d A (site z)) t) =
      avoiding (good A t X) X := by
    ext z
    simp only [avoiding,mem_filter,off A t X z size,and_iff_right (show (good A t X).card ≠ k from h)]
  rw [e,← mul_div_assoc]
  have le : (good A t X).card ≤ q := (card_le_univ _).trans (by simpa)
  apply (eq_div_iff (by exact_mod_cast (Nat.choose_pos le).ne')).mpr
  exact_mod_cast exact_avoidance hk (good A t X) X

private lemma layer_sum (hk : k ≤ q) (A : Roles q k) (j : ℕ) (t : Bool)
    (size : ∀ X : Finset (Fin q), (liftEdge t X).card = d+1 ↔ X.card = j) :
    (∑ z : Fin k ↪ Fin q, ((q.choose j : ℚ) - (part (selected d A (site z)) t).card)) =
      Fintype.card (Fin k ↪ Fin q) * ∑ X ∈ layer q j, miss A t X := by
  classical
  have count (z : Fin k ↪ Fin q) :
      (q.choose j : ℚ) - (part (selected d A (site z)) t).card =
      ∑ X ∈ layer q j, if X ∉ part (selected d A (site z)) t then (1:ℚ) else 0 := by
    rw [sum_boole,sub_eq_iff_eq_add',← Nat.cast_add]
    apply congrArg Nat.cast
    have sub : part (selected d A (site z)) t ⊆ layer q j := fun X h =>
      in_layer.mpr ((size X).mp (mem_selected.mp (mem_part.mp h)).1)
    have h := card_filter_add_card_filter_not (s := layer q j)
      (fun X => X ∈ part (selected d A (site z)) t)
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub,layer_size] at h
    exact h.symm
  simp_rw [count]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun X hx => per_row hk A t X ((size X).mpr (in_layer.mp hx))

/-- The expected missed density, with the smaller chord's weights,
is at least its lower-layer weight. -/
theorem average (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (room : k ≤ q)
    (ls : LSStatement k (d+1)) {A : Roles q k} (cross : CrossDependent d A) (ins : Inserts A) :
    AverageBound q k d A := by
  classical
  let _ : Nonempty (Fin k ↪ Fin q) := ⟨Fin.castLEEmb room⟩
  have pos : (0:ℚ) < Fintype.card (Fin k ↪ Fin q) := by exact_mod_cast Fintype.card_pos
  unfold AverageBound
  apply (mul_le_mul_iff_right₀ pos).mp
  conv_rhs => rw [mul_add,← mul_assoc,← mul_assoc]
  rw [← layer_sum (d := d) room A (d+1) false (by simp [liftEdge]),
    ← layer_sum (d := d) room A d true (by simp [liftEdge]),
    sum_mul,sum_mul,← sum_add_distrib]
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  have bound : ((part (selected d A (site z)) false).card : ℚ) * star q (k-1) d +
       (part (selected d A (site z)) true).card * (q-(k-1)).choose (d+1) ≤
       (q.choose (d+1) : ℚ) * star q (k-1) d := by
    exact_mod_cast site_chord hk pop ls cross ins z
  linarith only [bound]

#print axioms per_row
#print axioms average
end Erdos1020.Selector
