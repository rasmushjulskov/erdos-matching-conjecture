import Erdos1020General.ChordExtend

/-! Change the order of sampling an upper row and a lower subrow.
The auxiliary singleton is uniform on the unused points of the lower row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} [DecidableEq α] {s : Finset α} {n t r : ℕ}

def JointAvg (r : ℕ) (f : Row n → Row n → ℝ) :=
  avg (space r (Fin n)) fun X => avg (layer (r-1) X) (f X)

def Couples (n r : ℕ) : Prop :=
  ∀ f : Row n → Row n → ℝ,
    JointAvg r f = avg (space (r-1) (Fin n)) (fun Y => extend Y (fun X => f X Y))

theorem complement (h : r+t = s.card) (f : Finset α → ℝ) :
    avg (layer r s) (fun X => f (s \ X)) = avg (layer t s) f := by
  rw [← avg_disj_marginal _ _ _ h.le]
  refine avg_congr fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have e : (s \ X).card = t := by rw [card_sdiff_of_subset sub,sz]; omega
  rw [← e,layer,powersetCard_self,avg,sum_singleton,card_singleton,Nat.cast_one,div_one]

theorem couples (hr : 1 ≤ r) (hn : r ≤ n) : Couples n r := by
  intro f
  let S := (univ : Finset (Fin n))
  have sz : n-r+r = S.card := by simp [S, Nat.sub_add_cancel hn]
  have e := avg_disj_comm S (n-r) (r-1) (fun C Y => f (S \ C) Y)
  unfold JointAvg space
  rw [← complement sz (fun X => avg (layer (r-1) X) (f X)), e]
  refine avg_congr fun Y hy => ?_
  have size := (mem_powersetCard.mp hy).2
  have cap : 1 + (n-r) = (S \ Y).card := by
    rw [card_sdiff_of_subset (subset_univ Y),size,card_univ,Fintype.card_fin]; omega
  rw [← complement cap]
  apply avg_congr
  intro I _
  have split : S \ ((S \ Y) \ I) = Y ∪ I := by
    ext x
    by_cases h : x ∈ Y <;> simp [S,h]
  rw [split]

theorem adj_extend (hr : 1 ≤ r) (hn : r ≤ n) (H f : Row n → ℝ) :
    ip r (nested (r-1) H) f = ip (r-1) H (fun Y => extend Y f) := by
  have h := couples hr hn (fun X Y => H Y * f X)
  unfold JointAvg extend at h
  simp only [avg_mul_right,avg_mul_left] at h
  exact h

theorem lower_identity (hn : r ≤ n) (H : Row n → ℝ) :
    mean r (nested (r-1) H) = mean (r-1) H :=
  avg_inc_marginal (by simpa using hn : r ≤ (univ : Finset (Fin n)).card) (Nat.sub_le r 1) H

theorem extend_constant {Y : Row n} (room : 1 ≤ Yᶜ.card) (a : ℝ) :
    extend Y (fun _ => a) = a := avg_const (powersetCard_nonempty.mpr room) a

theorem extend_lin {Y : Row n} (room : 1 ≤ Yᶜ.card) (c : Fin n → ℝ) :
    extend Y (lin c) = lin c Y + lin c Yᶜ / Yᶜ.card := by
  have e : extend Y (lin c) = avg (layer 1 Yᶜ) (fun I => lin c Y + lin c I) := by
    apply avg_congr
    intro I hI
    have d := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI).1
    exact sum_union d
  rw [e,avg_add,avg_const (powersetCard_nonempty.mpr room),EMC.Spec.restricted_lin _ room,
    Nat.cast_one,one_div,div_eq_inv_mul]

theorem off_conditional {k : ℕ} {G : Family n} {H : Row n → ℝ}
    (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (q : Row n → ℝ) (hq : ∀ Y, 0 ≤ q Y) :
    0 ≤ JointAvg r (fun X Y => H Y * q Y * (slack k r G H X -
      1/(k:ℝ) / (rate n r * lowWeight (k+1) r) *
        (upWeight k r - mean (r-1) H + rate n r * secondField r H X))) := by
  rw [couples (by omega : 1 ≤ r) (off_size hk hr pop).2.1.le]
  refine div_nonneg (sum_nonneg fun Y _ => ?_) (Nat.cast_nonneg _)
  unfold extend
  rw [avg_mul_left]
  by_cases hy : 0 < H Y
  · have h := p.lower_localizes hk hr pop ls Y hy
    have cap : 1 ≤ Yᶜ.card := le_trans (Nat.le_add_right _ _) (p.off_size_lower hk hr pop hy).2
    rw [avg_sub,avg_mul_left,avg_add,avg_const (powersetCard_nonempty.mpr cap),avg_mul_left]
    exact mul_nonneg (mul_nonneg hy.le (hq _)) (sub_nonneg.mpr h)
  have he := le_antisymm (le_of_not_gt hy) (p.range Y).1
  simp [he]

#print axioms couples
#print axioms adj_extend
#print axioms off_conditional
end Erdos1020.Slice
